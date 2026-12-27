import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25591 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123159664394326) (lf 155655) (lf 155655)) (node (lf 8560118009301034107016) (lf 9445723834631716569100) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 134154714497220) (lf 8560226095687728234544) (lf 134154714497220) (lf 134154714497220)) (lf 114852675792889672658288700)) (node (node (lf 10604372102) (lf 105564659515436) (lf 10604372102) (lf 10604372102)) (node (lf 105564995961000) (lf 130851414065166) (lf 105564995961000) (lf 105564995961000)) (node (lf 140202833862815) (lf 129755660517446) (lf 140202833862815) (lf 140202833862815)) (lf 3178761)) (node (node (lf 10478164998020038606860) (lf 8117306057544056471560) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723570810925) (lf 96768029491236) (lf 68723570810925) (lf 68723570810925)) (lf 61029942616135) (lf 3293511)) (node (node (lf 125905424130211) (lf 7674539165976971395084) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369543813) (lf 108864268189756) (lf 15369543813) (lf 15369543813)) (lf 13503516619794991923246) (lf 3383707))) (node (node (node (lf 13221798021) (lf 2064508) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 8191093037137563779086) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376087579) (lf 8117450201319434911804) (lf 6376087579) (lf 6376087579)) (lf 9335178535360133824700)) (node (node (lf 1243022086335823890) (lf 9298023806540972556346) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 1564839) (lf 7231862351899992031258) (lf 1564839) (lf 1564839)) (node (lf 141302345490653) (lf 8781641085360360095824) (lf 141302345490653) (lf 141302345490653)) (lf 3227925)) (node (node (lf 52231030431759) (lf 7231916385199915925512) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100905906333) (lf 8191147092427720228900) (lf 139100905906333) (lf 139100905906333)) (lf 1071983720075411622) (lf 3539287)) (node (node (lf 8412526040113757855876) (lf 103363488743436) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15637979273) (lf 1622086) (lf 15637979273) (lf 15637979273)) (lf 2056403) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 6862999529118679597084) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 140747018862606) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332555767837) (lf 8781695117560772362300) (lf 53332555767837) (lf 53332555767837)) (lf 2105473)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 130852219371546) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 130856782774366) (lf 15772475619) (lf 15772475619)) (lf 3440941)) (node (node (lf 10671595673) (lf 8117504215927661133832) (lf 10671595673) (lf 10671595673)) (node (lf 17114341567) (lf 8781541981979301953572) (lf 17114341567) (lf 17114341567)) (lf 7449976939) (lf 3424615)) (node (node (lf 26940786663461) (lf 7305757406889440149516) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 1900648) (lf 7449747535) (lf 7449747535)) (lf 16443547861) (lf 1376296))) (node (node (node (lf 17985536013) (lf 6862963506918730334248) (lf 17985536013) (lf 17985536013)) (node (lf 1071961176664227982) (lf 8117450176030667472910) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135030266232520916) (lf 8707854102468317904964) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 141304358969569)) (node (node (lf 837756402579759250) (lf 8559919828922833928200) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026797) (lf 8781587012478017601562) (lf 35738222026797) (lf 35738222026797)) (node (lf 130307497681061) (lf 9445804944504986124382) (lf 130307497681061) (lf 130307497681061)) (lf 3277117)) (node (node (lf 2617548835) (lf 8560289124092278980616) (lf 2617548835) (lf 2617548835)) (node (lf 17248559295) (lf 8781641061171104284708) (lf 17248559295) (lf 17248559295)) (lf 1639370194860933164) (lf 3391859)) (node (node (lf 97318121824393) (lf 8117504218126684389388) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430150867) (lf 140753327095916) (lf 14430150867) (lf 14430150867)) (lf 8389615675) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 9445777877827245113356) (lf 59926672416805) (lf 59926672416805)) (node (lf 1540278906820018198) (lf 127555160834096) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 141304224719085)) (node (node (lf 1204243) (lf 139649520484396) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 8781641049076476379150) (lf 103916265447589) (lf 103916265447589)) (node (lf 1144037465621479638) (lf 8560280150977884684358) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178765)) (node (node (lf 103914386186381) (lf 96766150443016) (lf 103914386186381) (lf 103914386186381)) (node (lf 139101174472891) (lf 114360215797796) (lf 139101174472891) (lf 139101174472891)) (lf 13208337187768711561254) (lf 3260747)) (node (node (lf 95119098552453) (lf 9445426597056309575692) (lf 95119098552453) (lf 95119098552453)) (node (lf 1468229558850871302) (lf 127555966140476) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 140203773452463) (lf 1245208))) (node (node (node (lf 4764803079) (lf 139654889193596) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884133) (lf 9445471634152094990350) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832853147) (lf 108864268189756) (lf 14832853147) (lf 14832853147)) (lf 14093889002893577273406)) (node (node (lf 5838675991) (lf 116561118134336) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 8191093043734633545754) (lf 4362543157) (lf 4362543157)) (node (lf 141302345474257) (lf 8781650092559614853200) (lf 141302345474257) (lf 141302345474257)) (lf 3244315)) (node (node (lf 10671579279) (lf 8560081958509419560968) (lf 10671579279) (lf 10671579279)) (node (lf 9298023808194401632412) (lf 8117414159328276348964) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66527500754985) (lf 3277149)) (node (node (lf 6912548903) (lf 1146892) (lf 6912548903) (lf 6912548903)) (node (lf 1044949476048404616) (lf 129755660517446) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 8389599349) (lf 117658348077086))) (node (node (node (lf 145138219294726) (lf 9298113862040845713436) (lf 145138219294726) (lf 145138219294726)) (node (lf 97318524477583) (lf 8117360104038119899150) (lf 97318524477583) (lf 97318524477583)) (node (lf 12839366271999406669852) (lf 8117504248913009967172) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023808609)) (node (node (lf 101165338640520) (lf 139653278580836) (lf 101165338640520) (lf 101165338640520)) (node (lf 9150449853405299277976) (lf 96767358402586) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1876069) (lf 140753058660456) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 15101075615) (lf 8781587002582412951560) (lf 15101075615) (lf 15101075615)) (node (lf 12819226783) (lf 8560226089090658467876) (lf 12819226783) (lf 12819226783)) (lf 8255299691) (lf 3309929)) (node (node (lf 31339370061861) (lf 8781496932788888633356) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302181903) (lf 122060555403356) (lf 5302181903) (lf 5302181903)) (lf 13872528070710125199416) (lf 102266124582956))) (node (node (node (lf 10470137988) (lf 102265856147496) (lf 10470137988) (lf 10470137988)) (node (lf 35737416605737) (lf 8781532962685419290638) (lf 35737416605737) (lf 35737416605737)) (node (lf 1135028616763703452) (lf 8781650085962545086532) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141303956119745)) (node (node (lf 981886983952621714) (lf 8190993954647226564616) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064504349) (lf 127553684439066) (lf 33539064504349) (lf 33539064504349)) (lf 130307766132901) (lf 3375425)) (node (node (lf 15235080355) (lf 78074720927756) (lf 15235080355) (lf 15235080355)) (node (lf 17248559293) (lf 8781695104366632828964) (lf 17248559293) (lf 17248559293)) (lf 130307900350637) (lf 3375481)) (node (node (lf 97318121808009) (lf 8781587004781436207116) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430134419) (lf 7305793455477668479024) (lf 14430134419) (lf 14430134419)) (lf 16980599003) (lf 136351925076026)))) (node (node (node (node (lf 1335431) (lf 139653010145376) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 6936669404126758780942) (lf 33538124849165) (lf 33538124849165)) (node (lf 122060220809366) (lf 8191345257408394657840) (lf 122060220809366) (lf 122060220809366)) (lf 141304224522429)) (node (node (lf 115459056910483) (lf 139649654702126) (lf 115459056910483) (lf 115459056910483)) (node (lf 134153036562613) (lf 9445732842930482954254) (lf 134153036562613) (lf 134153036562613)) (node (lf 1144036915530088606) (lf 120960238452816) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3293453)) (node (node (lf 14832345229) (lf 114358336749576) (lf 14832345229) (lf 14832345229)) (node (lf 139100906021021) (lf 127554355527716) (lf 139100906021021) (lf 139100906021021)) (lf 131407277777063) (lf 3244369)) (node (node (lf 99517413499013) (lf 7231862344203410636812) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027382981) (lf 114362363281476) (lf 14027382981) (lf 14027382981)) (lf 139654017630382) (lf 98966515908636))) (node (node (node (lf 9597689991) (lf 6346436651858344083484) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877965025444) (lf 108861181181966) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698569883) (lf 120958896275516) (lf 14698569883) (lf 14698569883)) (lf 141304358887615)) (node (node (lf 10671562903) (lf 139650862661696) (lf 10671562903) (lf 10671562903)) (node (lf 8120639529) (lf 103364428267546) (lf 8120639529) (lf 8120639529)) (node (lf 1153045214564942032) (lf 9445795929609149972560) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490079)) (node (node (lf 14966579351) (lf 8117414143935113560072) (lf 14966579351) (lf 14966579351)) (node (lf 8523358271) (lf 8117450188125295378468) (lf 8523358271) (lf 8523358271)) (lf 15638257893) (lf 3318163)) (node (node (lf 15503532199) (lf 129751768203276) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 120960238452816) (lf 745551) (lf 745551)) (lf 7852564565) (lf 139648580960286))) (node (node (node (lf 10268778631) (lf 9371954881531346681884) (lf 10268778631) (lf 10268778631)) (node (lf 131403519221903) (lf 8781442890692871716878) (lf 131403519221903) (lf 131403519221903)) (node (lf 139103322218715) (lf 120959433146436) (lf 139103322218715) (lf 139103322218715)) (lf 70926889590849)) (node (node (lf 10404368998033204142098) (lf 139654620758136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 138001528610971) (lf 8117414153830718210074) (lf 138001528610971) (lf 138001528610971)) (node (lf 59930430971941) (lf 8560289170271767347292) (lf 59930430971941) (lf 59930430971941)) (lf 3359031)) (node (node (lf 15101075609) (lf 127552476479496) (lf 15101075609) (lf 15101075609)) (node (lf 35738356260913) (lf 120957285662756) (lf 35738356260913) (lf 35738356260913)) (lf 16040943843) (lf 3260781)) (node (node (lf 57727112224777) (lf 8191237151226128269324) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 140752253354076) (lf 1712209) (lf 1712209)) (lf 136905641238713) (lf 1409068))) (node (node (node (lf 1171471) (lf 126455112319016) (lf 1171471) (lf 1171471)) (node (lf 97318524526761) (lf 9445624756539425865742) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332690001951) (lf 9445804930211334963268) (lf 53332690001951) (lf 53332690001951)) (lf 1157563659344150720)) (node (node (lf 6241361947) (lf 6493947543058389352456) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860061) (lf 8191345245313766752282) (lf 68723570860061) (lf 68723570860061)) (lf 134706081079461) (lf 3195205)) (node (node (lf 55528088969251) (lf 8190993956846249820172) (lf 55528088969251) (lf 55528088969251)) (node (lf 9445602264933595545776) (lf 114361021104176) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 130307833233580) (lf 3187075)) (node (node (lf 128104447385737) (lf 127552744914956) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132995625029) (lf 8191237171017337569328) (lf 51132995625029) (lf 51132995625029)) (lf 17114816699) (lf 1572928)))) (node (node (node (node (lf 11074084997) (lf 138553766936676) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865974057410596) (lf 6936714440123032567822) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 6376104027) (lf 8560289146082511536176) (lf 6376104027) (lf 6376104027)) (lf 9445872513900345131228)) (node (node (lf 3557007385) (lf 9298023803242437673012) (lf 3557007385) (lf 3557007385)) (node (lf 1396149973103722518) (lf 9445804900524521013262) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 70925010329681) (lf 140751448047696) (lf 70925010329681) (lf 70925010329681)) (lf 3244303)) (node (node (lf 1302559) (lf 127552476479496) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 7231916400593078714404) (lf 106115557073053) (lf 106115557073053)) (lf 1071984270166999238) (lf 3408215)) (node (node (lf 8412526040113757855906) (lf 8191093036038052151308) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027382921) (lf 127556503011396) (lf 14027382921) (lf 14027382921)) (lf 2056437) (lf 123155772080156))) (node (node (node (lf 10134610055) (lf 6862963500321660567580) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 122055320911886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 68725718605909) (lf 130854501072956) (lf 68725718605909) (lf 68725718605909)) (lf 1153061709118554302)) (node (node (lf 14429642899) (lf 139652204838996) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 1261594) (lf 12416622745) (lf 12416622745)) (node (lf 6913024035) (lf 130856648556636) (lf 6913024035) (lf 6913024035)) (lf 3227941)) (node (node (lf 122606218076303) (lf 8781532959386884407304) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341855) (lf 9445615761434799013924) (lf 8523341855) (lf 8523341855)) (lf 136904835899561) (lf 3391845)) (node (node (lf 15503581351) (lf 96766418878476) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 130855843250256) (lf 1925339) (lf 1925339)) (lf 16712114357) (lf 102265856147496))) (node (node (node (lf 11342651529) (lf 139648446742556) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176731410598) (lf 8560136005003482988558) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103322218709) (lf 130855037943876) (lf 139103322218709) (lf 139103322218709)) (lf 14167680482238421270592)) (node (node (lf 120407194837147) (lf 6493884492663606050824) (lf 120407194837147) (lf 120407194837147)) (node (lf 137451571470490) (lf 8117459189826991996954) (lf 137451571470490) (lf 137451571470490)) (node (lf 107598678076773038304280612) (lf 8781695136252470034526) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359035)) (node (node (lf 123158188507292) (lf 8191345235418162102280) (lf 123158188507292) (lf 123158188507292)) (node (lf 70922862534705) (lf 130852890460196) (lf 70922862534705) (lf 70922862534705)) (lf 68726792478821) (lf 3211631)) (node (node (lf 89464347826477860678582308) (lf 108861046964236) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 184724396580942) (lf 140752387571806) (lf 184724396580942) (lf 184724396580942)) (lf 140754200461496) (lf 116559910174766))) (node (node (node (lf 1216014783430770703) (lf 7084360466799689891884) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 864788446912544936) (lf 120955809267726) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105784551419033653416149022) (lf 9445669823322025230406) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3252619)) (node (node (lf 4093878285) (lf 90169080578056) (lf 4093878285) (lf 4093878285)) (node (lf 35738221912093) (lf 8560289133987883630618) (lf 35738221912093) (lf 35738221912093)) (lf 8707908163813707907236) (lf 3342661)) (node (node (lf 10773132750418941878306) (lf 6051225687487578062860) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 21744091205) (lf 127555160834096) (lf 21744091205) (lf 21744091205)) (lf 1957999) (lf 3416479)) (node (node (lf 128105521160329) (lf 8191345237617185357836) (lf 128105521160329) (lf 128105521160329)) (node (lf 134705007206597) (lf 8117459201921619902512) (lf 134705007206597) (lf 134705007206597)) (lf 70926889492573) (lf 123159530176596))))) (node (node (node (node (node (lf 286727) (lf 1753174) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 8560289126291302236172) (lf 1417261) (lf 1417261)) (node (lf 134155184283844) (lf 8707800048277673082928) (lf 134155184283844) (lf 134155184283844)) (lf 141304224768237)) (node (node (lf 11678113926) (lf 9298023798844391161900) (lf 11678113926) (lf 11678113926)) (node (lf 105564995944616) (lf 140747018862606) (lf 105564995944616) (lf 105564995944616)) (node (lf 140202699612375) (lf 130855172161606) (lf 140202699612375) (lf 140202699612375)) (lf 3211529)) (node (node (lf 10537361549) (lf 8560027915313891016712) (lf 10537361549) (lf 10537361549)) (node (lf 68723570745373) (lf 103365099356196) (lf 68723570745373) (lf 68723570745373)) (lf 57731273252903) (lf 3162443)) (node (node (lf 99517413499043) (lf 84671790792716) (lf 99517413499043) (lf 99517413499043)) (node (lf 125358554259588) (lf 1540156) (lf 125358554259588) (lf 125358554259588)) (lf 13503584176538449985582) (lf 3473791))) (node (node (node (lf 1105927) (lf 2080894) (lf 1105927) (lf 1105927)) (node (lf 130304812916909) (lf 8560027918612425900046) (lf 130304812916909) (lf 130304812916909)) (node (lf 14967087323) (lf 8560172059089269456956) (lf 14967087323) (lf 14967087323)) (lf 9445872510601273245884)) (node (node (lf 1243039678521868306) (lf 8412670162993851039802) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 1564823) (lf 7674584209669826576410) (lf 1564823) (lf 1564823)) (node (lf 15101321437) (lf 9445723872015111913552) (lf 15101321437) (lf 15101321437)) (lf 3277077)) (node (node (lf 10551960982613777399830) (lf 96766150443016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7084401006900703232156) (lf 8781442902787499622436) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1908841) (lf 3178845)) (node (node (lf 1368103) (lf 107761535320076) (lf 1368103) (lf 1368103)) (node (lf 15638077577) (lf 120959567364166) (lf 15638077577) (lf 15638077577)) (lf 1859795) (lf 139648446742556))) (node (node (node (lf 1122313) (lf 7084360458003596869660) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 7231916388498450808846) (lf 61026049777679) (lf 61026049777679)) (node (lf 68725987057693) (lf 108864805060676) (lf 68725987057693) (lf 68725987057693)) (lf 70927023841401)) (node (node (lf 3825410057) (lf 126459138850916) (lf 3825410057) (lf 3825410057)) (node (lf 12416524441) (lf 140747824168986) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 140752387571806) (lf 15504007331) (lf 15504007331)) (lf 3440943)) (node (node (lf 15100797085) (lf 8191291192222633558024) (lf 15100797085) (lf 15100797085)) (node (lf 12819325103) (lf 9445624768634053771300) (lf 12819325103) (lf 12819325103)) (lf 7315742819) (lf 3457383)) (node (node (lf 22542605918217) (lf 103363488743436) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465167) (lf 1933420) (lf 5436465167) (lf 5436465167)) (lf 16443547829) (lf 136350717116456))) (node (node (node (lf 147337511141389) (lf 94569274638376) (lf 147337511141389) (lf 147337511141389)) (node (lf 1450033) (lf 8191237152325639897102) (lf 1450033) (lf 1450033)) (node (lf 1008927827197329564) (lf 8781641078763290329156) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 141304358969537)) (node (node (lf 981871590655615122) (lf 78074452492296) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026781) (lf 9445669799132769419290) (lf 35738222026781) (lf 35738222026781)) (lf 125909316706469) (lf 3309885)) (node (node (lf 1306097770557636643) (lf 9445732839631948070920) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 106115557171377) (lf 8560289139485441769508) (lf 106115557171377) (lf 106115557171377)) (lf 1639378441399517228) (lf 3424627)) (node (node (lf 128104984289447) (lf 8191291194421656813580) (lf 128104984289447) (lf 128104984289447)) (node (lf 14698586323) (lf 140753461313646) (lf 14698586323) (lf 14698586323)) (lf 8255266875) (lf 105565599039546)))) (node (node (node (node (lf 1204357) (lf 1835104) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 9445804899425009385484) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609976631495) (lf 129754184122416) (lf 122609976631495) (lf 122609976631495)) (lf 141304224719069)) (node (node (lf 221203) (lf 105564793733166) (lf 221203) (lf 221203)) (node (lf 134702591025317) (lf 9445723835731228196878) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008928926708973726) (lf 9445723866517553774662) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195149)) (node (node (lf 121506572230797) (lf 103363220307976) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021045) (lf 1343524) (lf 139100906021045) (lf 139100906021045)) (lf 131407277777123) (lf 3342667)) (node (node (lf 125905692598437) (lf 90169349013516) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503909063) (lf 129754989428796) (lf 15503909063) (lf 15503909063)) (lf 139654017663206) (lf 92369446043676))) (node (node (node (lf 1543626759) (lf 7895918118056491204636) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 96766553096206) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967070931) (lf 8117459208518689669180) (lf 14967070931) (lf 14967070931)) (lf 14093884496544365527102)) (node (node (lf 2080563219) (lf 123158187999296) (lf 2080563219) (lf 2080563219)) (node (lf 4362543145) (lf 8560027925209495666714) (lf 4362543145) (lf 4362543145)) (node (lf 15101305041) (lf 9445732879214366670928) (lf 15101305041) (lf 15101305041)) (lf 3326235)) (node (node (lf 12819095707) (lf 8707655911099364409352) (lf 12819095707) (lf 12819095707)) (node (lf 9298010295745849426076) (lf 8781496945983028166692) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66527500738601) (lf 3342685)) (node (node (lf 6912532515) (lf 120955675049996) (lf 6912532515) (lf 6912532515)) (node (lf 127556637982856) (lf 130855172161606) (lf 127556637982856) (lf 127556637982856)) (lf 8121131109) (lf 123155906297886))) (node (node (node (lf 1188972293469052934) (lf 8265105201110486532124) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 131403519221927) (lf 8191147080333092323342) (lf 131403519221927) (lf 131403519221927)) (node (lf 12839492374438441861148) (lf 8191291225207982391364) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023808577)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (node (lf 1414197357364871227) (lf 8781442897289941483546) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 57731139264581) (lf 130857722298476) (lf 57731139264581) (lf 57731139264581)) (lf 3244337)) (node (node (lf 12953297049) (lf 9445669789237164769288) (lf 12953297049) (lf 12953297049)) (node (lf 17114325167) (lf 8707800041680603316260) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 3178861)) (node (node (lf 26940786647049) (lf 7674728317161321299980) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 127558113624156) (lf 7449862223) (lf 7449862223)) (lf 1693423836756607032) (lf 105564659515436))) (node (node (node (lf 11543879812) (lf 116559507521576) (lf 11543879812) (lf 11543879812)) (node (lf 1369121227842879528) (lf 108861181181966) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1135030266232471708) (lf 9445732872617296904260) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1157564759124410560)) (node (node (lf 1286173) (lf 8707502788712033533960) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 129752707727386) (lf 68723570860085) (lf 68723570860085)) (lf 134705812644005) (lf 3408193)) (node (node (lf 124255955353763) (lf 7231763265011608305676) (lf 124255955353763) (lf 124255955353763)) (node (lf 12953526449) (lf 103365904662576) (lf 12953526449) (lf 12953526449)) (lf 139104127639725) (lf 3408249)) (node (node (lf 128104984289445) (lf 9445669791436188024844) (lf 128104984289445) (lf 128104984289445)) (node (lf 14698569875) (lf 7674728336952530599984) (lf 14698569875) (lf 14698569875)) (lf 16980598971) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 126459138850916) (lf 1335443) (lf 1335443)) (node (lf 59927477723173) (lf 84671925010446) (lf 59927477723173) (lf 59927477723173)) (node (lf 118211594469526) (lf 8560280138883256778800) (lf 118211594469526) (lf 118211594469526)) (lf 139104664527069)) (node (node (lf 1946361875) (lf 7084387492795500675124) (lf 1946361875) (lf 1946361875)) (node (lf 134152768102564) (lf 8707908115977032499214) (lf 134152768102564) (lf 134152768102564)) (node (lf 1843297) (lf 122059750096976) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 14832607389) (lf 1114120) (lf 14832607389) (lf 14832607389)) (node (lf 106115557138605) (lf 129753378816036) (lf 106115557138605) (lf 106115557138605)) (lf 128108608413863) (lf 3260753)) (node (node (lf 125906229502117) (lf 7674584201973245181964) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637995717) (lf 1605700) (lf 15637995717) (lf 15637995717)) (lf 1144045712696983726) (lf 102265050841116))) (node (node (node (lf 10134560903) (lf 92369446043676) (lf 10134560903) (lf 10134560903)) (node (lf 1062946280693858444) (lf 114358739402766) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16846119067) (lf 122058407919676) (lf 16846119067) (lf 16846119067)) (lf 140204578824415)) (node (node (lf 10268893319) (lf 123159530176596) (lf 10268893319) (lf 10268893319)) (node (lf 8120639513) (lf 107762474844186) (lf 8120639513) (lf 8120639513)) (node (lf 6913040483) (lf 122060555403356) (lf 6913040483) (lf 6913040483)) (lf 3457315)) (node (node (lf 12819095695) (lf 107761266884616) (lf 12819095695) (lf 12819095695)) (node (lf 4228341791) (lf 8191237164420267802660) (lf 4228341791) (lf 4228341791)) (lf 16712016103) (lf 3375457)) (node (node (lf 11745419427) (lf 130851279847436) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 122059750096976) (lf 876623) (lf 876623)) (lf 16980582645) (lf 94569274638376))) (node (node (node (lf 92919001325701) (lf 125354795368476) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384938639) (lf 7231970431693979353102) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709890977949) (lf 122058944790596) (lf 123709890977949) (lf 123709890977949)) (lf 70926889394241)) (node (node (lf 10404369013426501156891) (lf 139654889193596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 104466222637210) (lf 8560136011600552755226) (lf 104466222637210) (lf 104466222637210)) (node (lf 64328477483077) (lf 8781650099156684619868) (lf 64328477483077) (lf 64328477483077)) (lf 3424567)) (node (node (lf 105563720745112) (lf 129751499767816) (lf 105563720745112) (lf 105563720745112)) (node (lf 70922862583857) (lf 122056797306916) (lf 70922862583857) (lf 70922862583857)) (lf 16846282987) (lf 3309933)) (node (node (lf 31339370061833) (lf 8560172032700990390284) (lf 31339370061833) (lf 31339370061833)) (node (lf 184724396580942) (lf 127558247841886) (lf 184724396580942) (lf 184724396580942)) (lf 141303956185273) (lf 136350985551916))) (node (node (node (lf 1215997190170861574) (lf 136350717116456) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 106114751783085) (lf 114358739402766) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701855) (lf 114362497499206) (lf 69825498701855) (lf 69825498701855)) (lf 3162371)) (node (node (lf 33537051025421) (lf 7231817306008113594376) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977645) (lf 8560280126788628873242) (lf 35738221977645) (lf 35738221977645)) (lf 130307497435301) (lf 3227973)) (node (node (lf 55528357404707) (lf 8559928838321111941132) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 1441840) (lf 1613893) (lf 1613893)) (lf 138554371817644) (lf 3219847)) (node (node (lf 101716705222793) (lf 129751768203276) (lf 101716705222793) (lf 101716705222793)) (node (lf 64327672045637) (lf 8560172052492199690288) (lf 64327672045637) (lf 64327672045637)) (lf 16846250171) (lf 136352327729216)))) (node (node (node (node (lf 13221568645) (lf 1884262) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 7231862345302922264590) (lf 103915728511141) (lf 103915728511141)) (node (lf 6241869907) (lf 8781650074967428808752) (lf 6241869907) (lf 6241869907)) (lf 9445872513900345131196)) (node (node (lf 5704491033) (lf 126455917625396) (lf 5704491033) (lf 5704491033)) (node (lf 1564857) (lf 90170288537626) (lf 1564857) (lf 1564857)) (node (lf 70925010313297) (lf 8191345275000580702288) (lf 70925010313297) (lf 70925010313297)) (lf 3293455)) (node (node (lf 17044242358287) (lf 129751499767816) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472861) (lf 7674638258362913259556) (lf 139101174472861) (lf 139101174472861)) (lf 1071984270166999206) (lf 3424599)) (node (node (lf 8412490009117514285188) (lf 8781388846397831544844) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15637995657) (lf 129755526299716) (lf 15637995657) (lf 15637995657)) (lf 2007267) (lf 125354795368476))) (node (node (node (lf 11208351879) (lf 7084324429206577840156) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 127552879132686) (lf 1433647) (lf 1433647)) (node (lf 51133398294557) (lf 140750105870396) (lf 51133398294557) (lf 51133398294557)) (lf 1153061709118423230)) (node (node (lf 10671546503) (lf 125359358771296) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 120956614574106) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 140752253354076) (lf 15504023779) (lf 15504023779)) (lf 3309861)) (node (node (lf 122606218043535) (lf 108860778528776) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 108862657576996) (lf 12953575611) (lf 12953575611)) (lf 15638241449) (lf 3457381)) (node (node (lf 15503515783) (lf 8117360102938608271372) (lf 15503515783) (lf 15503515783)) (node (lf 1917146) (lf 140751448047696) (lf 1917146) (lf 1917146)) (lf 16980549861) (lf 105564391079976))) (node (node (node (lf 756688309476966532) (lf 9372062967922403770396) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071953480082833550) (lf 8781496933888400261134) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709890928797) (lf 140750642741316) (lf 123709890928797) (lf 123709890928797)) (lf 141304359002361)) (node (node (lf 120407060603027) (lf 7231754255613330292744) (lf 120407060603027) (lf 120407060603027)) (node (lf 137451705688218) (lf 8191246166121964421146) (lf 137451705688218) (lf 137451705688218)) (node (lf 130307766132963) (lf 9445777922907221852254) (lf 130307766132963) (lf 130307766132963)) (lf 3391803)) (node (node (lf 123158188507288) (lf 8560280116893024223240) (lf 123158188507288) (lf 123158188507288)) (node (lf 11806492703664705601592) (lf 140748495257636) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 59930565189677) (lf 3285391)) (node (node (lf 97318121824421) (lf 8781541968785162420236) (lf 97318121824421) (lf 97318121824421)) (node (lf 22549364817) (lf 129757942218856) (lf 22549364817) (lf 22549364817)) (lf 136905574121656) (lf 1425454))) (node (node (node (lf 9961593105864873598982) (lf 9297969755648862617644) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 864788446912544936) (lf 122055320911886) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105785658228184424664121374) (lf 120959567364166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3318163)) (node (node (lf 6241361933) (lf 6493992579054663139336) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311917) (lf 8781650062872800903194) (lf 68723839311917) (lf 68723839311917)) (lf 9003056068993060733092) (lf 3162439)) (node (node (lf 10773348923201055662114) (lf 6493947545257412608012) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 178127595274309) (lf 129754184122416) (lf 178127595274309) (lf 178127595274309)) (lf 61030076833839) (lf 3441021)) (node (node (lf 8560081976655523119240) (lf 8560280119092047478796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1098999269653364932) (lf 8781541988576371720240) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 70926889492541) (lf 125358553464916))))) (node (node (node (node (node (lf 286739) (lf 139652339056726) (lf 286739) (lf 286739)) (node (lf 33538393350181) (lf 8781650055176219508748) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 120958090969136) (lf 1761367) (lf 1761367)) (lf 139105067180253)) (node (node (lf 11678236815) (lf 123156845821996) (lf 11678236815) (lf 11678236815)) (node (lf 1482805) (lf 8191345238716696985614) (lf 1482805) (lf 1482805)) (node (lf 122610245099679) (lf 140750776959046) (lf 122610245099679) (lf 122610245099679)) (lf 3227913)) (node (node (lf 12684861595) (lf 8707601867903835865096) (lf 12684861595) (lf 12684861595)) (node (lf 95509714830349899516968988) (lf 107763145932836) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 13208364209916567371846) (lf 3195211)) (node (node (lf 125906229436579) (lf 8117261023746805940236) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 120958896275516) (lf 1630279) (lf 1630279)) (lf 13503584176538181550126) (lf 3277185))) (node (node (node (lf 1006706695) (lf 138555109113976) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577741) (lf 8707601871202370748430) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832853203) (lf 8781532987974186729532) (lf 14832853203) (lf 14832853203)) (lf 2089087)) (node (node (lf 1243039680132513810) (lf 9150539925943575281722) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1368215) (lf 90170288537626) (lf 1368215) (lf 1368215)) (node (lf 15101321425) (lf 8560289163674697580624) (lf 15101321425) (lf 15101321425)) (lf 3162395)) (node (node (lf 10551960982613777367054) (lf 8117360100739585015816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9298023808194401697964) (lf 7231970443788607258660) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66527500755045) (lf 3195229)) (node (node (lf 2751782947) (lf 108861046964236) (lf 2751782947) (lf 2751782947)) (node (lf 127557309087940) (lf 122059079008326) (lf 127557309087940) (lf 127557309087940)) (lf 137455329886418) (lf 92369580261406))) (node (node (node (lf 22541666164743) (lf 98966515908636) (lf 22541666164743) (lf 22541666164743)) (node (lf 61027123585039) (lf 7305703364793423233038) (lf 61027123585039) (lf 61027123585039)) (node (lf 68725718556701) (lf 8117459212916736180292) (lf 68725718556701) (lf 68725718556701)) (lf 70927023841377)) (node (node (lf 10268893321) (lf 136354743648356) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 7231916395095520575514) (lf 16711622825) (lf 16711622825)) (node (lf 15772442787) (lf 129757942218856) (lf 15772442787) (lf 15772442787)) (lf 3506479)) (node (node (lf 12953313433) (lf 8560226073697495678984) (lf 12953313433) (lf 12953313433)) (node (lf 12819325087) (lf 114360215797796) (lf 12819325087) (lf 12819325087)) (lf 8255283307) (lf 3506535)) (node (node (lf 26940786663433) (lf 8117414146134136815628) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 1949806) (lf 6375989319) (lf 6375989319)) (lf 16443416757) (lf 138549740404776))) (node (node (node (lf 147337511141389) (lf 98967321215016) (lf 147337511141389) (lf 147337511141389)) (node (lf 26941189365801) (lf 8560172033800502018062) (lf 26941189365801) (lf 26941189365801)) (node (lf 9298167940976811344028) (lf 9445723865418042146884) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224751809)) (node (node (lf 981886983952629915) (lf 7231763262812585050120) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311931) (lf 120956614574106) (lf 68723839311931) (lf 68723839311931)) (lf 134706081112293) (lf 3326269)) (node (node (lf 11208532131) (lf 9445804897225986129928) (lf 11208532131) (lf 11208532131)) (node (lf 12953559225) (lf 8781650068370359042084) (lf 12953559225) (lf 12953559225)) (lf 13429788191944845590572) (lf 3473779)) (node (node (lf 128104447402121) (lf 8560226075896518934540) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295916691) (lf 7231970450385677025328) (lf 14295916691) (lf 14295916691)) (lf 17114833147) (lf 116560715481146)))) (node (node (node (node (lf 1335429) (lf 136354475212896) (lf 1335429) (lf 1335429)) (node (lf 59927477755949) (lf 6051225688587089690638) (lf 59927477755949) (lf 59927477755949)) (node (lf 118211661586583) (lf 130853695766576) (lf 118211661586583) (lf 118211661586583)) (lf 141304224653533)) (node (node (lf 10403111059) (lf 126455514972206) (lf 10403111059) (lf 10403111059)) (node (lf 103366442524836) (lf 8560289127390813863950) (lf 103366442524836) (lf 103366442524836)) (node (lf 1144037465621479582) (lf 8781650087062056714310) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3244301)) (node (node (lf 121508719730843) (lf 107761266884616) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399599773) (lf 120957285662756) (lf 103916399599773) (lf 103916399599773)) (lf 128108608643271) (lf 3178833)) (node (node (lf 125906229469349) (lf 6493992581253686394892) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503777927) (lf 130854501072956) (lf 15503777927) (lf 15503777927)) (lf 131407344877742) (lf 94568469331996))) (node (node (node (lf 2617368583) (lf 8264852999531353325596) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884109) (lf 103363622961166) (lf 130304812884109) (lf 130304812884109)) (node (lf 16846151899) (lf 8191246184813662093372) (lf 16846151899) (lf 16846151899)) (lf 141304358985967)) (node (node (lf 5838725143) (lf 125357211287616) (lf 5838725143) (lf 5838725143)) (node (lf 8120705081) (lf 9445471640749164757018) (lf 8120705081) (lf 8120705081)) (node (lf 17248821469) (lf 9445777915210640457808) (lf 17248821469) (lf 17248821469)) (lf 3391773)) (node (node (lf 14966579355) (lf 7231970428395444469768) (lf 14966579355) (lf 14966579355)) (node (lf 9298023808193998979228) (lf 7305793448880598712356) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1621353597059760168) (lf 3162463)) (node (node (lf 6912598055) (lf 122055186694156) (lf 6912598055) (lf 6912598055)) (node (lf 127557309087880) (lf 140750776959046) (lf 127557309087880) (lf 127557309087880)) (lf 8121131093) (lf 136350046027806))) (node (node (node (lf 145138219417609) (lf 9371909845535072895004) (lf 145138219417609) (lf 145138219417609)) (node (lf 105015240155279) (lf 8560081961807954444302) (lf 105015240155279) (lf 105015240155279)) (node (lf 12839492372788973043740) (lf 8707800059272789360708) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023611969)) (node (node (lf 17044376608787) (lf 139653412798566) (lf 17044376608787) (lf 17044376608787)) (node (lf 11585104751533025091610) (lf 7231970438291049119770) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 59930162520133) (lf 140753327095916) (lf 59930162520133) (lf 59930162520133)) (lf 3309873)) (node (node (lf 15100780697) (lf 120955406614536) (lf 15100780697) (lf 15100780697)) (node (lf 17114325151) (lf 8781587017975575740452) (lf 17114325151) (lf 17114325151)) (lf 15906726115) (lf 3195245)) (node (node (lf 57727649128485) (lf 107761535320076) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989263) (lf 129757136912476) (lf 6375989263) (lf 6375989263)) (lf 1693419988130267192) (lf 123156845821996))) (node (node (node (lf 11544002701) (lf 123156577386536) (lf 11544002701) (lf 11544002701)) (node (lf 1369129474381430828) (lf 8117459183229922230286) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53332690034719) (lf 8781695121958818873412) (lf 53332690034719) (lf 53332690034719)) (lf 1157564759124213952)) (node (node (lf 1946378253) (lf 6051225685288554807304) (lf 1946378253) (lf 1946378253)) (node (lf 33539064438813) (lf 130852219371546) (lf 33539064438813) (lf 33539064438813)) (lf 128108474179749) (lf 3547567)) (node (node (lf 1351717) (lf 78074720927756) (lf 1351717) (lf 1351717)) (node (lf 17248559289) (lf 107763951239216) (lf 17248559289) (lf 17248559289)) (lf 139104127590573) (lf 3424633)) (node (node (lf 101716168319113) (lf 120955675049996) (lf 101716168319113) (lf 101716168319113)) (node (lf 981902380739747986) (lf 107763951239216) (lf 981902380739747986) (lf 981902380739747986)) (lf 17114816747) (lf 123158187999296)))) (node (node (node (node (lf 89070240841860) (lf 1867876) (lf 89070240841860) (lf 89070240841860)) (node (lf 59926403915789) (lf 8117261024846317568014) (lf 59926403915789) (lf 59926403915789)) (node (lf 122060220711062) (lf 8707854091473201627184) (lf 122060220711062) (lf 122060220711062)) (lf 139104664527037)) (node (node (lf 5704458259) (lf 102266661453876) (lf 5704458259) (lf 5704458259)) (node (lf 134153036538020) (lf 8781695092272004923406) (lf 134153036538020) (lf 134153036538020)) (node (lf 53332690051153) (lf 129756331606096) (lf 53332690051153) (lf 53332690051153)) (lf 3162383)) (node (node (lf 121508719730829) (lf 120955406614536) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138589) (lf 130852890460196) (lf 106115557138589) (lf 106115557138589)) (lf 131407143526599) (lf 3293521)) (node (node (lf 125906229436549) (lf 90169349013516) (lf 125906229436549) (lf 125906229436549)) (node (lf 13356277897) (lf 120959433146436) (lf 13356277897) (lf 13356277897)) (lf 811091) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 9150341751067296202780) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877965025420) (lf 1163278) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 9224371956933029675162) (lf 127555966140476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140203773386943)) (node (node (lf 14429659287) (lf 9298185950421209350228) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 108861986488346) (lf 12953526453) (lf 12953526453)) (node (lf 6778806307) (lf 127558113624156) (lf 6778806307) (lf 6778806307)) (lf 3522851)) (node (node (lf 14966579343) (lf 8117450172732132589576) (lf 14966579343) (lf 14966579343)) (node (lf 8523341883) (lf 8707745998485074772004) (lf 8523341883) (lf 8523341883)) (lf 15638257833) (lf 3440993)) (node (node (lf 15503515811) (lf 140746884644876) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 127557308317776) (lf 876635) (lf 876635)) (lf 16712114405) (lf 95668786282536))) (node (node (node (lf 10268778629) (lf 126454307012636) (lf 10268778629) (lf 10268778629)) (node (lf 131404458745999) (lf 103363622961166) (lf 131404458745999) (lf 131404458745999)) (node (lf 139103053766869) (lf 127556503011396) (lf 139103053766869) (lf 139103053766869)) (lf 70926620958785)) (node (node (lf 10404369013426366930962) (lf 6051162634893771505672) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 137451705696443) (lf 107762474844186) (lf 137451705696443) (lf 137451705696443)) (node (lf 57731139018789) (lf 9445732885811436437596) (lf 57731139018789) (lf 57731139018789)) (lf 3473719)) (node (node (lf 123155906789528) (lf 130851011411976) (lf 123155906789528) (lf 123155906789528)) (node (lf 35738222010417) (lf 127554355527716) (lf 35738222010417) (lf 35738222010417)) (lf 1126030764565946594) (lf 3342701)) (node (node (lf 57727649128457) (lf 8781532961585907662860) (lf 57727649128457) (lf 57727649128457)) (node (lf 184724396580942) (lf 129757271130206) (lf 184724396580942) (lf 184724396580942)) (lf 140754200461544) (lf 138550008840236))) (node (node (node (lf 1216014782356905990) (lf 138549740404776) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 106114751783081) (lf 8117504219226196017166) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825364418591) (lf 8191291226307494019142) (lf 69825364418591) (lf 69825364418591)) (lf 3195139)) (node (node (lf 51129237069837) (lf 84671522357256) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977629) (lf 8781641055673546145818) (lf 35738221977629) (lf 35738221977629)) (lf 134705543946405) (lf 3260741)) (node (node (lf 55528357437477) (lf 8781289767206029213708) (lf 55528357437477) (lf 55528357437477)) (node (lf 178127595274309) (lf 120958090969136) (lf 178127595274309) (lf 178127595274309)) (lf 1135037413930598572) (lf 3375485)) (node (node (lf 128105521225897) (lf 130851279847436) (lf 128105521225897) (lf 128105521225897)) (node (lf 6241820741) (lf 8707746005082144538672) (lf 6241820741) (lf 6241820741)) (lf 16846119099) (lf 138551351017536)))) (node (node (node (node (lf 11074117765) (lf 136354877866086) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 90169483231246) (lf 97318390243469) (lf 97318390243469)) (node (lf 8255152219) (lf 7305793462074738245692) (lf 8255152219) (lf 8255152219)) (lf 9445872513900345000124)) (node (node (lf 5704687641) (lf 139650057355316) (lf 5704687641) (lf 5704687641)) (node (lf 1515687) (lf 6493992588950267789338) (lf 1515687) (lf 1515687)) (node (lf 1585337444088922204) (lf 8560280156475442823248) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3326223)) (node (node (lf 52228882915343) (lf 130851011411976) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971885) (lf 96768029491236) (lf 139100905971885) (lf 139100905971885)) (lf 1044962122311188646) (lf 3473751)) (node (node (lf 8412526037914533249156) (lf 9445471633052583362572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077637) (lf 130855037943876) (lf 15638077637) (lf 15638077637)) (lf 2007251) (lf 1277980))) (node (node (node (lf 13355835527) (lf 94568469331996) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 129751902421006) (lf 26941189316623) (lf 26941189316623)) (node (lf 68725718605853) (lf 8560280145480326545468) (lf 68725718605853) (lf 68725718605853)) (lf 1153061708313116862)) (node (node (lf 14429708439) (lf 136354475212896) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 122056126218266) (lf 12953526441) (lf 12953526441)) (node (lf 15772459235) (lf 127558247841886) (lf 15772459235) (lf 15772459235)) (lf 3375401)) (node (node (lf 122608365592719) (lf 8117459179931387346952) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 8117459195324550135844) (lf 12953575599) (lf 12953575599)) (lf 1117020816129425576) (lf 3359079)) (node (node (lf 8486285992611741450374) (lf 8560081960708442816524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436465223) (lf 1802332) (lf 5436465223) (lf 5436465223)) (lf 16980549845) (lf 123156577386536))) (node (node (node (lf 1155085) (lf 7822176178857304195102) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410574) (lf 7305793436785970806798) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 139103322218653) (lf 8191345268403510935620) (lf 139103322218653) (lf 139103322218653)) (lf 141304359002337)) (node (node (lf 120409073885339) (lf 7674476113383164837896) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548349) (lf 8560181047596826542106) (lf 1548349) (lf 1548349)) (node (lf 128108474425509) (lf 8781713150650979549278) (lf 128108474425509) (lf 128108474425509)) (lf 3522875)) (node (node (lf 123158188490904) (lf 8781641045777941495816) (lf 123158188490904) (lf 123158188490904)) (node (lf 12953575613) (lf 8191345250811324891172) (lf 12953575613) (lf 12953575613)) (lf 68726792478765) (lf 3309935)) (node (node (lf 92919941079177) (lf 9445624755439914237964) (lf 92919941079177) (lf 92919941079177)) (node (lf 1835217) (lf 130857453863016) (lf 1835217) (lf 1835217)) (lf 140754200363192) (lf 105565196386356))) (node (node (node (lf 96217938911367) (lf 7084387488397454164012) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318457409704) (lf 127552879132686) (lf 97318457409704) (lf 97318457409704)) (node (lf 105785658228184424395685918) (lf 122059079008326) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326211)) (node (node (lf 6241624093) (lf 6936714436824497684488) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311901) (lf 9445777885523826507802) (lf 68723839311901) (lf 68723839311901)) (lf 9003074085041038983332) (lf 3211591)) (node (node (lf 10773348927599370633253) (lf 6936669403027247153164) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 15369674949) (lf 130853695766576) (lf 15369674949) (lf 15369674949)) (lf 69826438324271) (lf 3539325)) (node (node (lf 8560118005452542083208) (lf 8707854071681992327180) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 120960574963908) (lf 114361021104176) (lf 120960574963908) (lf 120960574963908)) (lf 70926889361469) (lf 1736788))))) (node (node (node (node (node (lf 141839281831942) (lf 125359358771296) (lf 141839281831942) (lf 141839281831942)) (node (lf 26941055082509) (lf 9445732841830971326476) (lf 26941055082509) (lf 26941055082509)) (node (lf 1540282755446358038) (lf 122057602613296) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 139105067180221)) (node (node (lf 95668115988614) (lf 136350985551916) (lf 95668115988614) (lf 95668115988614)) (node (lf 4094074917) (lf 8560280120191559106574) (lf 4094074917) (lf 4094074917)) (node (lf 140202699579551) (lf 8191345269503022563398) (lf 140202699579551) (lf 140202699579551)) (lf 3326217)) (node (node (lf 14832345243) (lf 8781388844198808289288) (lf 14832345243) (lf 14832345243)) (node (lf 106115557187765) (lf 108862657576996) (lf 106115557187765) (lf 106115557187765)) (lf 13208364209916567371814) (lf 3244363)) (node (node (lf 99517413531813) (lf 8191048000041778364428) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757849094) (lf 122058407919676) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 131407411994799) (lf 3309953))) (node (node (node (lf 1543577607) (lf 139654620758136) (lf 1543577607) (lf 1543577607)) (node (lf 103915460010125) (lf 8781388847497343172622) (lf 103915460010125) (lf 103915460010125)) (node (lf 16846135515) (lf 9445615774628938547260) (lf 16846135515) (lf 16846135515)) (lf 70927023726687)) (node (node (lf 2080579607) (lf 139650460008506) (lf 2080579607) (lf 2080579607)) (node (lf 104465954029718) (lf 8117306067439661121562) (lf 104465954029718) (lf 104465954029718)) (node (lf 17248821471) (lf 8707863116264642429008) (lf 17248821471) (lf 17248821471)) (lf 3195163)) (node (node (lf 10671579287) (lf 8191147077034557440008) (lf 10671579287) (lf 10671579287)) (node (lf 9298023808194401697948) (lf 103365099356196) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 57731273498665) (lf 3244381)) (node (node (lf 3154452519) (lf 114358605185036) (lf 3154452519) (lf 3154452519)) (node (lf 114362498449544) (lf 127556637229126) (lf 114362498449544) (lf 114362498449544)) (lf 2007157) (lf 94568603549726))) (node (node (node (lf 145137145552902) (lf 7084387479601361141788) (lf 145137145552902) (lf 145137145552902)) (node (lf 11142328850567662002214) (lf 96766553096206) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12839492374438441861204) (lf 9445624786226239815748) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841345)) (node (node (lf 12416393353) (lf 138553766936676) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 7305703371390492999706) (lf 16711622809) (lf 16711622809)) (node (lf 1053968771944571042) (lf 130857453863016) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3178801)) (node (node (lf 15100797081) (lf 8707800026287440527368) (lf 15100797081) (lf 15100797081)) (node (lf 17114325179) (lf 8191291207615796346916) (lf 17114325179) (lf 17114325179)) (lf 7449960547) (lf 3539303)) (node (node (lf 57727112241161) (lf 8560136003903971360780) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731143) (lf 2097280) (lf 7449731143) (lf 7449731143)) (lf 1693423836756607080) (lf 139649252048936))) (node (node (node (lf 94568470126724) (lf 7822257249148155150376) (lf 94568470126724) (lf 94568470126724)) (node (lf 35737416622121) (lf 8707745986390446866446) (lf 35737416622121) (lf 35737416622121)) (node (lf 1135030266232520860) (lf 8560289157077627813956) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224555201)) (node (node (lf 981886983818403986) (lf 78074452492296) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064504365) (lf 122056126218266) (lf 33539064504365) (lf 33539064504365)) (lf 130307766132933) (lf 3350935)) (node (node (lf 15235063971) (lf 6051171644292049518604) (lf 15235063971) (lf 15235063971)) (node (lf 12953559217) (lf 9445732855025110859812) (lf 12953559217) (lf 12953559217)) (lf 1639378441399468076) (lf 3252619)) (node (node (lf 101716705222821) (lf 8707800028486463782924) (lf 101716705222821) (lf 101716705222821)) (node (lf 14698602707) (lf 103365904662576) (lf 14698602707) (lf 14698602707)) (lf 16980599019) (lf 1523770)))) (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 84671925010446) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609976533143) (lf 140749300564016) (lf 122609976533143) (lf 122609976533143)) (lf 141304224653501)) (node (node (lf 14161240211) (lf 138550143057966) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925860) (lf 8781650056275731136526) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1144037465621446814) (lf 9445732873716808532038) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3260685)) (node (node (lf 12684861581) (lf 108860778528776) (lf 12684861581) (lf 12684861581)) (node (lf 139100906021037) (lf 122056797306916) (lf 139100906021037) (lf 139100906021037)) (lf 131407277777095) (lf 3211601)) (node (node (lf 125905424130181) (lf 6936714439023520940044) (lf 125905424130181) (lf 125905424130181)) (node (lf 126458200121478) (lf 108864805060676) (lf 126458200121478) (lf 126458200121478)) (lf 139654017663150) (lf 95667980976156))) (node (node (node (lf 4764852231) (lf 9371657643955939688476) (lf 4764852231) (lf 4764852231)) (node (lf 846773498580074636) (lf 107761669537806) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967070875) (lf 114361826410556) (lf 14967070875) (lf 14967070875)) (lf 141304358887647)) (node (node (lf 10268893331) (lf 136352327729216) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 96767358402586) (lf 3825541145) (lf 3825541145)) (node (lf 17248821457) (lf 8781713142954398154832) (lf 17248821457) (lf 17248821457)) (lf 3440927)) (node (node (lf 10671546511) (lf 103363220307976) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 107763145932836) (lf 4362592287) (lf 4362592287)) (lf 1621361843598295080) (lf 3211615)) (node (node (lf 11745435815) (lf 127552744914956) (lf 11745435815) (lf 11745435815)) (node (lf 127557309071496) (lf 1704016) (lf 127557309071496) (lf 127557309071496)) (lf 8389566549) (lf 138549069316126))) (node (node (node (lf 92919001325703) (lf 123155772080156) (lf 92919001325703) (lf 92919001325703)) (node (lf 131404458762415) (lf 8707655914397899292686) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709890978005) (lf 9445669822222513602628) (lf 123709890978005) (lf 123709890978005)) (lf 70926889590881)) (node (node (lf 32437673631771) (lf 138555109113976) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559963) (lf 103364428267546) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930430971973) (lf 140753461313646) (lf 59930430971973) (lf 59930430971973)) (lf 3326257)) (node (node (lf 15101075613) (lf 122054918258696) (lf 15101075613) (lf 15101075613)) (node (lf 1581121) (lf 9445669804630327558180) (lf 1581121) (lf 1581121)) (lf 16846266603) (lf 3244397)) (node (node (lf 31338833158153) (lf 8117450174931155845132) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731087) (lf 130856648556636) (lf 7449731087) (lf 7449731087)) (lf 141303956283625) (lf 126455380754476))) (node (node (node (lf 94568470126724) (lf 125355600674856) (lf 94568470126724) (lf 94568470126724)) (node (lf 1369129474381414440) (lf 8191246159524894654478) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 69825498701911) (lf 9445777908613570691140) (lf 69825498701911) (lf 69825498701911)) (lf 1157564758855778496)) (node (node (lf 4093878299) (lf 84671522357256) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860077) (lf 140747824168986) (lf 68723570860077) (lf 68723570860077)) (lf 134706081079493) (lf 3178821)) (node (node (lf 24741763391523) (lf 8117206980551277395980) (lf 24741763391523) (lf 24741763391523)) (node (lf 17248559281) (lf 108863462883376) (lf 17248559281) (lf 17248559281)) (lf 138554371817700) (lf 3449251)) (node (node (lf 128105521160357) (lf 122055186694156) (lf 128105521160357) (lf 128105521160357)) (node (lf 1744981) (lf 8117450194722365145136) (lf 1744981) (lf 1744981)) (lf 17114816731) (lf 126456722931776)))) (node (node (node (node (lf 9463472261) (lf 136354743648356) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 90169483231246) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794139) (lf 8781641067768174051376) (lf 1794139) (lf 1794139)) (lf 139104127525053)) (node (node (lf 5704491027) (lf 9297996781644673400884) (lf 5704491027) (lf 5704491027)) (node (lf 516153) (lf 9445777878926756741134) (lf 516153) (lf 516153)) (node (lf 70925010329693) (lf 130855843250256) (lf 70925010329693) (lf 70925010329693)) (lf 3211535)) (node (node (lf 990895282651873420) (lf 122054918258696) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472885) (lf 140748495257636) (lf 139101174472885) (lf 139101174472885)) (lf 131407143297191) (lf 3342673)) (node (node (lf 6641602578041397330052) (lf 8117306059743079727116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077639) (lf 122058944790596) (lf 15638077639) (lf 15638077639)) (lf 1666398940121808978) (lf 116558702215196))) (node (node (node (lf 13355786375) (lf 6641602571436743295004) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763625100) (lf 120955809267726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1810525) (lf 129754989428796) (lf 1810525) (lf 1810525)) (lf 1153061709118554334)) (node (node (lf 10671546515) (lf 138552693194836) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 114359544709146) (lf 12416622761) (lf 12416622761)) (node (lf 7181492323) (lf 129757136912476) (lf 7181492323) (lf 7181492323)) (lf 3195173)) (node (node (lf 105014032031887) (lf 8191237149027105013768) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 8781532974780047196196) (lf 4228243487) (lf 4228243487)) (lf 16712016101) (lf 3514795)) (node (node (lf 11745419399) (lf 7231916387398939181068) (lf 11745419399) (lf 11745419399)) (node (lf 181426532859982) (lf 129756331606096) (lf 181426532859982) (lf 181426532859982)) (lf 16712114389) (lf 98967321215016))) (node (node (node (lf 11342520453) (lf 136349911810076) (lf 11342520453) (lf 11342520453)) (node (lf 855780697969049742) (lf 8117414147233648443406) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 139103053766813) (lf 129755526299716) (lf 139103053766813) (lf 139103053766813)) (lf 14167680482238421467232)) (node (node (lf 102815008792731) (lf 76974940848136) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004373065261210) (lf 108861986488346) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 59930162274341) (lf 9445804943405474496604) (lf 59930162274341) (lf 59930162274341)) (lf 3522871)) (node (node (lf 1008911880251736216) (lf 140746616209416) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 70922862567473) (lf 129753378816036) (lf 70922862567473) (lf 70922862567473)) (lf 1941613) (lf 3162479)) (node (node (lf 57728185999369) (lf 9445615748240659480588) (lf 57728185999369) (lf 57728185999369)) (node (lf 22549241934) (lf 130856782774366) (lf 22549241934) (lf 22549241934)) (lf 1153058410180968632) (lf 139649520484396))) (node (node (node (lf 1216014783430647814) (lf 6862999537914772619308) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 106114751766697) (lf 8781587005880947834894) (lf 106114751766697) (lf 106114751766697)) (node (lf 105785658228184424664186958) (lf 8781587036667273412678) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3227907)) (node (node (lf 51131384569883) (lf 8191047997842755108872) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 9445723842328297963546) (lf 68723839311925) (lf 68723839311925)) (lf 9003074085041039229092) (lf 3293509)) (node (node (lf 55528894308389) (lf 9445372553860781031436) (lf 55528894308389) (lf 55528894308389)) (node (lf 21743960133) (lf 122057602613296) (lf 21743960133) (lf 21743960133)) (lf 138554371768492) (lf 3391869)) (node (node (lf 128104984289417) (lf 140746884644876) (lf 128104984289417) (lf 128104984289417)) (node (lf 121510330785989) (lf 108863462883376) (lf 121510330785989) (lf 121510330785989)) (lf 2072701) (lf 139650862661696)))) (node (node (node (node (lf 13221601413) (lf 2031736) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 8117306060842591354894) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241869851) (lf 107764756545596) (lf 6241869851) (lf 6241869851)) (lf 9445872513899808129212)) (node (node (lf 5704687645) (lf 105565599039546) (lf 5704687645) (lf 5704687645)) (node (lf 1515671) (lf 6936714446720102334490) (lf 1515671) (lf 1515671)) (node (lf 123710025212113) (lf 8707854109065387671632) (lf 123710025212113) (lf 123710025212113)) (lf 3195157)) (node (node (lf 52228882882575) (lf 140746616209416) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971869) (lf 8117360116132747804708) (lf 139100905971869) (lf 139100905971869)) (lf 1071984270166769830) (lf 3490135)) (node (node (lf 8412526040113556504708) (lf 96766418878476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027366537) (lf 140750642741316) (lf 14027366537) (lf 14027366537)) (lf 2056419) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 95667980976156) (lf 13355901063) (lf 13355901063)) (node (lf 34637904994319) (lf 130851414065166) (lf 34637904994319) (lf 34637904994319)) (node (lf 68725987057749) (lf 8560289152679581302844) (lf 68725987057749) (lf 68725987057749)) (lf 1148555359906676926)) (node (node (lf 14429642887) (lf 138553498501216) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 127553684439066) (lf 12953526425) (lf 12953526425)) (node (lf 15369789603) (lf 129757271130206) (lf 15369789603) (lf 15369789603)) (lf 3408169)) (node (node (lf 8191210140077751713934) (lf 114358336749576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 8560181053094384680996) (lf 12953575583) (lf 12953575583)) (lf 1925227) (lf 3408231)) (node (node (lf 1384489) (lf 7231970430594467725324) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 1818718) (lf 6376005711) (lf 6376005711)) (lf 16980549813) (lf 126455112319016))) (node (node (node (lf 17985404941) (lf 9150539910550412492830) (lf 17985404941) (lf 17985404941)) (node (lf 8781505959783715618958) (lf 107761669537806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139103053717661) (lf 8560280149878373056580) (lf 139103053717661) (lf 139103053717661)) (lf 141304359002305)) (node (node (lf 120407194820755) (lf 76974940848136) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738222026805) (lf 8191291202118238208026) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307497681093) (lf 9445795937305731367006) (lf 130307497681093) (lf 130307497681093)) (lf 3195197)) (node (node (lf 1335331) (lf 9445723832432693313544) (lf 1335331) (lf 1335331)) (node (lf 12953575601) (lf 8707854084876131860516) (lf 12953575601) (lf 12953575601)) (lf 1639378441399517284) (lf 3482023)) (node (node (lf 128104447402149) (lf 114358605185036) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839167571) (lf 140753058660456) (lf 5839167571) (lf 5839167571)) (lf 8523849851) (lf 1474612))) (node (node (node (lf 95668115988614) (lf 9297996777246626889772) (lf 95668115988614) (lf 95668115988614)) (node (lf 105564995961004) (lf 129751902421006) (lf 105564995961004) (lf 105564995961004)) (node (lf 123710025195679) (lf 127556637229126) (lf 123710025195679) (lf 123710025195679)) (lf 3383707)) (node (node (lf 51131384569869) (lf 90169080578056) (lf 51131384569869) (lf 51131384569869)) (node (lf 33538661785629) (lf 9445795899922336022554) (lf 33538661785629) (lf 33538661785629)) (lf 1892455) (lf 3227975)) (node (node (lf 95119098552483) (lf 7231817308207136849932) (lf 95119098552483) (lf 95119098552483)) (node (lf 14295801989) (lf 107764756545596) (lf 14295801989) (lf 14295801989)) (lf 13503584176538450182222) (lf 3359103)) (node (node (lf 8560118009301034123400) (lf 8781641047976964751372) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 134155184283858) (lf 8191291214212866113584) (lf 134155184283858) (lf 134155184283858)) (lf 68726792364093) (lf 138552693194836))))))
set_option maxRecDepth 524288 in
private def p25591 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e843a983bd06aa37c404483c5076638bc5d08753077a0d546f8808906ae0d3c3508bb717420ef46f389eb094e18bc710842d0cda18842d9866e8d430ef42fb86a10bfe119465846a1877a328c232c4a70c5e19b2044c357078a0ef404489431bea252a1aac20d176d02261ab834f078a0ef41aa89e3194e32ac6f384ad00c617dc17286890d1a1dc43b386a50d42252456f8107085211946b0815707de022406080a292930ec406a435580520d441aa835707920f141de83b10946108c6fa8cb113d6379c03185f705ca1a4c344868b1c461b9c3b88773189e1be4352868306ee01241f781c508ca02ac0838ae28ea70f1c1de89e901f20ecc1de83c7195e08344f483c5195204d46f8894900c21a4439887530ac2132434687670d421a243b886a50d9a379c6ee8ca104c638ec136826f047606fc0e580871c3a2d3271ec3e10b4938ee1e283c7077a32a425183b1069e0b9417b8e3b01ab022c06a4e3b95c2041c6b08157011203040504df99bf2158a71cc1d51a1138d62ff8e349c6f00440cd4e35877a3242719c011032d38c600780809c5f326c4f18ddd194d1ac639b86b09c5b133c6954e2b8e4a1c3a365c74d0ee61c3a34fc7730d3d1a1634287670d95388e23083f907ee388a714c7670d411cd63b687349c4f1a943b886ee8e371dbc38d4e25835e09626e0c4231b81388e1dd85530aa21692710c1351bc9387e1b682a70ba619c270ec009002231de11a819a98eb323463b83cb18e932361e083bf191937962538de49c3718bc2c74e19868a17ae2f582d49c2f005c0344e15820601a236fc6c90ee61b7a709c4970895384625783dc9c1f08d43e84e0d80d201b400e82309c1700c40414e0987de1132703c5f305a9381637386928e4b1dcc39246d38da60a62701c00900220a12700c4a70c5e1234247842b010200e42094dff891e10ac2094dfd9bda37ee00480809bf31d44691844a9bef108c2464df5884618bc250848c9be716f430d4285860a0a1411a81969be300c40404def885e038a6f6c11100d137ae1378de99ba21c526f3c3b31bb11d263a483789a93017c344868b0ee21dcc352868301a2000402445d182260572092c5d10b49034e329826c8157034c06a80ab1a9204926f2c62f0919378e2688b2e9bc3073469a4dd99bb201826efc21b04f137762ff821701fe376e2b18cf500c50db61b0836d054d376667a85629baf0f0c53d4d3383aa34ca6eac5f70ac5374e24d8c5a9ba31cc43664dcf826a122a037c00b00dd37360978133054d372e0d48ce29b931cc43a94dc7817210426b8c3471ae1371615c82909b87011c34ac6950ee21a026e0c4a308cd1c2e38583b69b7f1bc43874dbd80c236ee1ea8db98d261b9c38b4db7868a0b4a6dac0611b671a340248db18ece1a126d7c5990bb136b612b81b90b1536ae3b9874c9b530b1c3b04781819e0b32374c6e90eff1e043bf4da7858a175a6d2c421023a03426d1c08b01a136866c980608de31dcc3784d9f81a2367667c86889b37365402f4d99817a365e1f084129b2b0ddc6c9c6930dce1be26c8c6ff0ece1a626c7c72d0ee21c3236cc7810db136361a482568813136c2d243df815a0f7c2044d8b858a35ba29cc5390bad36260d782609b0f168430e4d8586961632683c1d90532341c35e4d838b7e0a4a6a4c2991a921aba6c0c0fd130935fe2f286369afb0c5c15a86d18b7e0a422e6c2990b9a1b443c087688edb1dbc3b64d7b8b7618726bcc2b5052135de2df861c8e3b1c743a1c75f0e8535d62dc82bb0bad35ce25d851c9ae317c431d467f8cfe1b4414c4d6f8b66175a6b6c34b0c7a092c1534d6b96022dec10a899e9ad3085c5b54d6782ea076239ec73d0f021af212ec5e50c71096e12d82a104b9359605780c89ac705940de46a38eb61a8a6b0c42901c5188e0958127054d187e31185990c3d357e2f582d891a302d41f0841089ef16ec310859f09ed130e2de8620836b06d4261851a89fb16642d083fe89f313e42cd84fc919f0a6c15081fc915f22bc467864711a135760888d5b803e01a26acc3410c75355e16181fe8e931bdc296867b8cf61d226aac22b1aa700740354d279a4e34b46a8c74f0de71d9c3794d4f857a07fc6a6c2a106e1352e16085dc9a931dbc3694d47803e01aa6a2c2c50bb9100e26788c487fb0ff42ce84029a8716642d083fa8403087403541b18362147a0fdc1fb053a08026a0c2c50bb534fe16385dc9a7b0b1c2ed4d3b837234e625d851a9a6f16d42ea4d35840e34ce0308d3184d634be34587730d9134b626783789a570184694c68d0cf319e437983789a4f133c2b04d258d1e348e3ad87289a43135c1bc4d1f87c6169268ec5bb0b49346e0e880489a33152c1dd4d178dee1aee39886ba9a2b10ac2d24d138a9615c2688c02f1a1f090403b4d0d885e0eea679ccf300c1342e0e58d09805201223b0c5b30bb11c6620385970e321de43b046fb8ee21bea683c7810da1341619e82609a0708ec13e4d01805e01da677c34d0bca33ba67fc68919fb1dc434a4cfb818a0a9a67cc7710d4933de35387730d2d33d63a987310d2133ce0bd86b98d1a1d9c35c4cf187be101a677c4810cba18ea676c1b1054d33ae0c0818f0029232e0dc852090e7232c293887299d306c428d4ce7816a1042672c1f503c60a9a671c4b30a0d06260bf81890029) (q (ReplayFast.packedGroup 6 0x381402f4e5b89aa396a730c4d506f1397e6848e5d82ea0de272dc3790a021bbc37d838885af0d0c16b4987930e1bf272cc5bd0c39395e37d86809cab007410e80669ca707c402d4e239bca18bc71144898c5e1222728c08b01e20342727ccfd00e9393609580e705aa17ac2d08599080211a2725c5f90acd157626687708ab31564226455b87ea15742ad8e49889a0afc6ff4e4782fa0294722c4c907de0e0a721c5f90ac5390665883789c7f27a402d4e3b8ac235446ff4e3583d60a0a717c0251a1d388e1dc858a8f0b059c3c24e2186de056a70ec1f7050138360b280149c0703ec03244f589c613d42d24e01885e37926ffc3f506f5035620f80d49bf314041c44ddd8b021d743804dcf803207a402d4dc784a2020a6cfc50f0b19341e2108d06991b009403a4bb7976e016a3c3c20f00c11e1626e850b098d1de612880848eef009403b4773807a021a288c51103791dc60b182988edf17c41a382d48ecf09046804765823a369400080748ec7150412085828ebf07840f982a68eb700f40404757877a264a39bc3bd07ad1bb610686cc8dcf171420043c5878a0ef464646758dda19d236ec6ed0db9165e3b785968da71dbc369467d8dce19f2372c6e70dc91aae37386aa8d3b1b9c34e46b58ee61ad2003c773000d1ade3b986b68e3f1cdc38f41638ebe058a39dc75f0e751ce63bc87768e631de439c46db8ef21b6a356c7790d591cb639887868dc71cc437147098eb61e1233bc7670ced1bfe3b386fe8d671dc435946738ee219ca383c7710ead1c163b8872c8b2f1d8c2cb47038eca165a1dbc709076d1b5638383b68d6b1c141db46b38e060eda14cc6d50531058e35981628ceb1ad40b140078cea001a33ec67d000d19de33b80068ce719cc0034d018792340229cc3e91b8d0b1616285389a5f0fbc2314d0781da022c6cf806499631bc43414caf80420fe4653c4f50705250e2138942993f04a46b08159001e02341af836b00fe31de12482a68ebb1cc43ae4c758c4e160a626c4230946373a613c2510b192ede1b589e8969f00bc34186970dfa011c024807500ee0e1c0548337169b069c4f34b4b842a2bc626b8d2a95c71a0c34b804700ea030408c815493d300cc4f44adf86be093c14049e9806a0a9a4f3c049008e0abc68349e38846128c245473d8e7a07624f0c3791aa215824d0c1111c2d1a1e373868693270f5c38789878d16017a4c0c2151605186e2dd861a929712a41ee41a183de0a9a0ccc1a1001a06624a4c03b04a6020a4a3c3e30869250e21285a4878b31d41e283c719512506465853c83f307e415346d785321bb436b46a78ee61a9a2e7c5cf0ce11d4e00c81f103411ca621781390ea51b3610789a0811302245d086cd0e512376341868b8ee61a2a394c3c518651a960c581fa8d4330842fc8c2681132e8404486cd078a0f2453d42bf8e521d6c37a408981122e841e383c504c61a8407586c91c22237470682bf02521b3c35242bf81d602140408255001e0afc25586a501c2038c21982d491bb03ac07c8a0500d20024077808102522bea3a9ce3101c51a9635289f901ee261a352c0f301fe2bc2350c08917421b3435283c50d9e1a823a6c5ef0c751d062ff85628dc307540308d2f04dd1b3e25583dc8d9b0224364c4a507b91a8610683dd09261a8465946a5878a32fa350c3b3076217fc6fc449f8bfa2f321aac7f70fda19243f94285893e0f72044cba1077a30bc5d083c9077a29cc5d083c5077a0a145d083c5077a37c45d9891117420ef41e38bb90d422e841de83550112021411d8dfd076609b436487730e9a2edc2b185fb0bfe380465146a1811202040048e15010a09545d083bd06aa00e401d83570d9a0b4c11d83b30d421a942b146cd810200e465884a70c5e37fc71046a586ae0d3c3a687730d9209ac0ea8bbb176a0a9c253862f0ba619ba350c2e50fcd1a4e3b7874081132e841e283bd01120a1609a8bb281132e843a983c5077a022414280f901fa2782142c2850d2603e44f146938d4a108c6fa86a10d251a9607c89e68d430d541d985fb0ac6379c3aa86a10dce1b3a15fc15902aa0afc1b846a181d60d54136823b010e003c07180ef13011a4e07c89ea850b0bf41ab83550d260a143508de701fe327a350c9e113d603dc710842f13011a4e4f18de7194d0a166fa89eb1bce32c2044cdf117420ef43a98355078a0ecc04488dd1286251c1428ddd12810a166f883b31bea252c2fd8dda811302245d083bd06aa0f1434982851936278c65385ff1bcd0a165d080890d260ef43a9835504c61a9464f89e700c61a4439886cd0dc609b4137823b037e072c0438b4b0012004401d8039050a17f4658836d0d411a965d080890d260ef41aa8263076638d43704693877a1d4c1aa83c50d26278c6538de700c617dc2fd869119561cc425686cd04da09bc11d81d5010e329401d803906da19b43188e1e8d270ef43a9835504c6128c2118df50d4a279c03186910d261cc437386cd0dc61be4136826f047606fc0e580871696002400882850bee388c6268379099231da352c3bd06aa098c1d986a50dc3379c2b1874d0ea21dcc3ad86c90dc209b4137823b037e072c0438e0313251a9601483bd06aa098c2fb85fb13d6018c71186910d16313c39887730d9a1a0c695804904da342c26481bf04762d3c70e80868113) (ReplayFast.packedGroup 6 0x393c0244839842e2e2217ac83910ee0bd443e4fe5841635a45bd45cf8c16173a441c113065121fe1088b1290f73f94441887b05be21fa7f2cfe510fa0bac43c4fe585ca0bdc43b4fe3816204fa059c0b3015e00527f0c3c300ed3f7e1e18dc3804a370c03b4fdd822618442354fdb8e1a0f5a3b2ccf919fa0f343b24fd98d161c3c1eb4fd7839a0a1c0be4fd586f2345c0be4fd389b6250a7e8c02f1ec902e605c80149f9f14541c74fcd8b8a0a4a05bc0b700293f2e30585c108d51dfe01280728e671dfc399407b805e0f2403d4fc987860f5a7e3cdbf07ad3dfe7bf83d690ab14a442a4fc58db21dd27e1cda106ed3f0601280489f7f00947b24fbd99fa34026d2cecb19ee36927ddc5311ae53ee634480609f6f15041e086b288fb0464202847c891704642454fb581f63e0c69284489f671c3c7d8c6f11cf53ebe20c83bf0d693eb6346868b0de61c3c1bb83d507de124c2354fab805e0e227d4cb4d00c13e9e1a482589f4b005c77d4fa38c4e11ea7d0c1151f3f08840364f9d801601a27cdc2c303f93e661b3827e9f2f041c6b04f95805e0e1a7c9c42f025a122a7c8c0d5014a0bac2264f8f8bfe1132728c41f1ca13e3615f844c8dcb1b9439546ab8d561caa7c5c377057e11227c4c12901013e1e0948df09f0b092467d4e4d9c9a038a5a6c0250eee01d40248047066e029c1328b4c9f0703ec02f4f8180520e1a7bfcdbf06ed3df607a805e8ab30fd407d805f0d121a3434786b30de6348c2ac837a9b5f18f431b829b1b5d3dee0dc851a9ef310bc0724f77802a06cc15345e98bce17a41dd4f75801200440cf4f7384aa3dc6099808488c70444231466f8cde19b42d98d4099eb134467a4f6f807a020a7b6c64706620d6a7b5c31f1b893da66968d270de63d9e1d9871107ad3d961e183d70e2e01da7b1c54b0ae53d862f2863a9c271064709473d8d1a1a2c3798d210e7a0de27afc42307753d7610a80609eb70f041eb4f599eae37e2296c52d0cf61c027abcf210e6d3d5624d83d29ea714fc2fb85728d27118c23584170bee1acc3a585628403007410045958d261c6c2838595080d1cf601486830dfa011c0248389055e1cf235fc54b0add10760148419083913660ec86bf09b1327e0838c9e9ea30ee42b84f4f820e1cc621484628d7f1cc435f4f4d8772118a7a5c4a109113d2679383d49e8f044476a4f458852039a727ce4f0d013d0e69184469e8307ac10f82829e7f139c6894f3d826a020279dc60d095a119c79cc3b90add3cde2d185549e6b0dbc09681589e671184798c54f0a9a0fe4797c3f70b493cb61b782828e2f1a7438b4f2b8d661c3236acdf90a821b52794cee10e6e3c9e34387169e2f3c5c1c44f258c1a11826e5c4f31b953c8e2f580e89e431bfc3884cf58ac233d40304f1f8e6e3c766dc80609e37107c35a4e65811639923bcc1350ef13c663bc82511b9a0dac0f382789e2f149c68446c799fa1b1a78ac54b0b1d05ee1bc86f70df21aec343817b00060122789c1bf04f904ee09d80809e233afc2b84f0f89761692786c42d08563bca785c4bf036605aa784c4d706f51c6601783c900e91b5637f86d4883b107420d8387008e02a41bb8379070e0e241f984b30e313c1e317858a9e0b090403c4e1981ce38640714d0f879e343a781c10b00d13c0615282589c0f381c6b04eff88ce118c2de85e70b493bf61f783769df708940354ef987c20ffa77bc4fd0aa93bd621984311de7137c27785a4876f348c1db472f8d4e1cba354c6ff0d513bc605e841483f315042b041e583ca07e2777c4211ddb0f2c3594c77810231dc0414d299a520192775c0311b9d31de1a48c769c0f04dc1dd8e0701cd3ba60c2801489eb0084219843109ea0e0a6fcc3c71bf1372e10f81988e7b06a439e8dca9dcf00440ce47218dae1c82772c041054d33fe67f805e9dc7152c6864e8b89e63a2a770c1d11a113b7e01280469dbb133c76dcd2900bd3b6624b84469daf08ac00e80669dab08940364ed39b2637fa768ce290d513b3e10380609d5716e47554ecd9d823402729c0191ca53b2e1e6811d00f13b2609a8df09d8f25246e68df09d8b12b42334ec3840e13546954ec18d2e1a2c0304ebf8a9e15342d24ebd8b860a5275dc08b01da369275cc197033613c41484eb787123ad611d84ff0b193ace4a185a50a9e0eea758c4c906f13abe2d184109cb70f1c72d4d9f8a96367a756c1670a1a131a755c2bb0bb13aa6009819a9d4f3a1c6844ea5871236446804ea3840e072c6da4cf3800633ca750c1d11d3f3984658ccb100913a7621885a49d371de41288949026604bc6e68ce506d60a0274cc4b30352141c2d88e978e7e1cc426c4e958ade3a4e309894307753a461a185ea9d1f3a1c71c4da381da368a746c8dd00bd3a2e2a5821f0ae13a261038d0b1d0f23740304e8581f60fd46cd4e838de236c472fce5f00c11cbe39784789d031d7c02d4e7f8c12169273ec60d0add39ee1fa8376976f087c5db4e79844a351a73bc5f70add39d634480649ce70abc7374e71804213cc1c1473b8ce219bc2f2863e88131394204470389b21cec3814e6f8e860a62736cdcd0102021401c824d054d39ae0408039054d38be1e78e2e9cd313242b84e6783aa012465883769ccb108438586ab01a12ede00c81e904fa2b7c141824b176e33ee0638cfa9cc7))) (q (q (ReplayFast.packedGroup 6 0x442e152803b18ed442601e875b025e31da7c5c3f51f1536566ca8064a203440458a5107849a04cc03f4e279cf6389c728510587820efc6694963892a126c4b1510386ce0dbc61d510184222e3287fc0f9170943f66e390fb86d607d414150f9844643de30b85769b27364c73d50e79e3a0f5a05ec61721ce43d205bc1f303ee3dbc12682490eb63a4401880bd071e06d405b50f584464142879c56f0772118278bc3bd00523c5a878c54b1c3543be1df90ed88421aca875c0291bf1436e0f390daa11b4234225413982720202718c107025238c46b050e983da016a74ec4331d39439e1dc8466a1cb36fc1ed50e3877215d2870c70f2045437e0dc87610a79437609a80849bbb14046ee50db8512066286cc325020a0b6a735c5990b3e13ea6e3cdcd1cd5309e128854b184e371c2c7827d04fe021405d834d057a33b205ec0bd054d435e3078f60a1ab135485c41fd84fa09fc15e81fca1a7185c0898dc098eb0f2c63a48cd8a02189c46640b780621d7c02b80b686c70d8c14150d18c4e208a867d0bf0e6d420e2588158a0e70de46df9022a03f085c80f48799afe420a17fc2ff10f133d610a8cf49eab0f047aa455b876a156a7f2c2dd1fc935a61078d689303085c4c0502f803240ba198c33120e53eae1e48faaa033149c80c4fdd895a3f72700c12d1c01035607880d4a19b0c546bc507d862e41f27e6c2b91f993dae2df8f6a8f0b15443c242c58b6a0b12865cdbf1f91432631387f7904e1fdc414c6511051431e85f83d6a18b0d9c14150c385220662860c429077542fe6df8378a17b080c2648574a17710a4083846684bf0cf412f50b986f242de6df8f5aa16b049c0a94479883211e26c7c5f30aa911ee6c7847aa16718ec2c74d859b0a162a83cc01920f142c6095835f02b13b4e7698f829a5f0ddc697805ea15f007c03350ad884e3bca855c029008d42a61de9010a14f08b403550a588323ed2851c54b0b19364628085809a2300bc1e48d911a2142866f88fa71c15427e1208d349b27364c701509d8de21d623a4c5010e91426e1178d129b4b022c1208da4846308c46a3509984761dda84bc8dd00992b8e0128ae2a12b029c4f3509399ca0a0a848c20f1c59423e0ea8cb11a59381e085842900d2002c703508d87620f52845c5b70ba9422675b86809e2708ec7894e399c7223743c344818b1a16441a68553090218ea7f9c449077e348c7f9508783a240f2842c3cd00e93bb620c8eec9d2300c46e3430f861e3a42706c0411c19420e31e8d7106820ca2300c5e10c0133c62388cf0a10317146e2507f8b5614ac2e4c2b10b9104fe05e813e8b971dec3b685ca86b708545e142a985520d6a83ec2b5051f16fc147507b8cca0b043b0507983d2066a83bc5b30ba941d61a5863ca0e7191c2ef8628a0e30c9c837c34305b541b61a1858ea0d71c5c76550698c22119a746c0251d1a0122833c2b70b860634149506596e6082c5c1506389923b6a82fc5b920bd418615d8290a0bf0aec2ed505d857616e41474eb787923ada82dc6d30d86091a82cc23b050135e62e28d78a0af03b455c50558c1e15ca829c20f1785414630b8572930703c44c1504f8b6e34f26c8cd911bf141361ab85fd0cb140c600b9030855709ac155826c822b0454824503b878600940ea903a8a27077c2898d628d8f38bc12086c69fb733f47ed4fe7879a3f9a363c6c704d5412600e9048a0970074113806aa093089c03350479e4e0f6a6fec1351bf90a3615c828ca04f00f438a90270eba0ed42bf5045805e37e2715ce2b0895410e1288f6e9e573cac1e94e37801238da820c3c7202137761e38ddd2021395e25d85188097395c025503f8182124c0ad503d8786009481dc3d71e4e0122684c7371e4e342281cc01700d540de0148d091cae37e22e8c3670ba140d6087822100cd40ce046812701c540c60878066a05f07740b28196a05b07a4141502b89e213842d250299b763e0a813c7150e1a1d74382847b08ee04642028087071e08ec27f8584a04b050c3ad5023892a0efc1ec502187820efc634501f8bfe15046ed501d878239ec6df8f54a0370ae40645019835212cc2844f178e1e1c3438886f10df636c478b8378a02f0f041ec448b8792122a381c5410a921c0a80ac54b1ebe1d341dd50139f8e34b275bc02f19fa1bec75b80769f2b08b4036448b8df633f40178f9500ea10142454ea1804a3a82808c0290711403e4a184609a5f03ac697500d841e379a805c377057e111a804c6f71b92157a803c0bd0821398e27485768e57112c731872aa00b03040ae5003811e0fb2800c5bd07fd3ffe09a875a9ffb183c2bb4ffb86c6079c1414f25840601aa772c42309423c92678c0ad19e100fe01f8ee49b7336e439b473182161cc27fcc0f30ec93fde00f83829e9300941e18f49008d3fd638b83d89fe71c4c1ea4ff19b76017a2e6c52b038a1732773c0091dcd2076295852710393fbe009819c9fdb006c1c14feb87923e527f4c3c307a93f9e08e8c8c9c9f03e402f4a93822201b22d6c5ad0b95299622c85bd0c31288e240834d0c7921fe43f8a1b1446133c512487f90fe135426b8a9290ff299c2688a6485670acc05386d290771f7c3f882df0fcd20de010838285ff0be417f82ed11250bd617a8879106e0b7c41d487985ea0b8c174887890fb085c43f4877804a) (ReplayFast.packedGroup 6 0x42568d985cf04c62d2c84a51b999fa36c45a651b58b9e46cc1e1901306de46d48cf8918a36b05b4131909580c21a346d8868919fa0f0c8098919004a1ddc03a8049034e0cdc0128075212a011a8d9c5cf237646d48dd84ad0b9e0dbc8d986f91c0a018410b8a3b145a404c30883bf0cda18bc51c51b5a36a085c8dc8d2d06ee29641f78fdca367173c8d951bb8b9e46cc37b86f90de63724702871100be28ec51b84cf20260f6c1d984430abd46e685b8a3ea36f1c447ad51b59c5a3a6454a51b39a5a29f22e8c4ad0ba1173e2e78b4b161546c61018282a35f33ec0ae51ad8bd61dbc33645cf8b9e0dbc8d68203205a244a8d6ca350b9e460c8d5c3a3122546a61e190e6a34f086c141501f81fe407a8d2c215142d468e5a58a1c8b9f173c708836f146a460c8cf91a19d0a2ec28c1c0610d161c3c70fcfc9175d13ae27585bf0331173e8c182151c220dbc2e78e1f1612467e1018fbf047609ec8cec1bf2079387e101836f03d609ec11d8fbf175d173e8c18217042a080c8ce8a17095a0dbc2e7878503d628b413d81130c22220c4a1824b049e19b42f882db2066387a8ced183042e38445198a3f1eb61c3c378837707de3f745165183946a0dbc8aec4ad22a701843448cfd0d1a36c40128047018201240df815b05021dfe08c823b0efd452e08c815693cf029c19b824313cd34be34586f11a5d416601286830d2e01243bb81bf20b14516075815880e7046403945659b2629e221ec6f91c0a0194377854122a610f42b251239b2631ea6cac46108ce0fbc0758d94a12f10a40868466a01b03b402f408981122dca73ac12902b118ce29d83ae86a303b47778e74827b00c487480191d924572055c1cb212e3b3a044cbaf0112448c055863281a704d471140ab81a602ac092c207041e2d5a069c125041e1e1c7b390e71e3e1a443458b3b077e40346e8870f007a143c5a983db230604d4711823b01a62d6a092cb57040e439c78f83bf1902467465f803d12a6460c8a2823b1a69022689186330112414c055c07100c2439c7e18f1f0d221a2434583b107820efc1f78dd119f21c3c6658c8319820f6c806803d1d92124c21f85f72306255465c823b231611ac13682ab04d630e4075810705ca0d440e280ab15d902261b98bc3041e1e1c8738fc31e3e1a4434583bf201a0fbc6e8870f07b610fc24985f7233a022401e914b177e143c09a813d0ee6388c11d825304da194c0928cba811331ec8c58088a33b3b248cdc39b18f9466601890e91d8d448e3198bc30f0e1a343799122a32f331426a8b568e93133c3a4519597663bbc55b511b820e446a7c7c3f508323e3a0d5c33b061217aa0b1c1ab02c5464e07d85f91bb544fe89f8046a3232d24695518f83aa40da5a4c4d7099e2d22399c1b90a3d18a63148733093934c66988786a2e70f048b9518d8e220ddc6d8918c9d330f048734e838e1e1c447418e98a31b026c855518b822611aa381c5470e05462615a82a6a30f08545804cdd877e33728c2c4c91a5545fe7b781b91f4d44e68bf8e148c6744e45d741258a1e1e142518423081e102c24686330b4a13ac0925183826a021a8bbc5890a791aae8bc86ab1ca145ce2a08580a27326a48b98b7322ee44e400e9146a2f73ffc1d35139a2f645c40218e1522fa3ffc3ad913915cd45f61b983a6a2f737b45de5177981645dc004801d22fe3cf40408083023208ec8bd8e2715d545ee8bd917ca2ef45dc70a9183092a408c3878aeb0e4a45e28c1cded196d45de6f69177196e332c7d9cfb31eb545de65f8fff0af245dc64051819cf60afc8bc517f80123e228b5cd2109ae084c8b5517d997e0efc1eb87151ba24514135517b84062a4c5e65179883e0fd40788448a2ef342439b81cb1d3145ce4d4891322e63b248bad171177d45ce4d08bbca2e33ecc81141e599f607928b7c4f9102945b610685ff0acd45ae2ff9136a2d3108435a8758a2cf126c1ed4125854e0684092853ca2cb0b0429e516382523e5a8b0c3a5028a1d6a8afd081052216fc235515d9ede1d6c0998dcd1eee06e48adc539071d44d601890e9003244d402d875b03ba3732874c019018e43a28acc6cb0acd455e19e83708acb0de46a88564a2ab0b3c153441d8df6107435951538a820f1c35951518a820f1c35a514f868218f27e3cfc71a413756085842900ce3754234514d8be60b628a5c38f0a1e0eba808c517071d3a6601483bd0e1e1c343888f170de21bec6d8837706f2404474c8048a2930efc8094dd5840637528a3cf67161545160e58b56a287059c26351418a82158a89fc0950ce53a5e2598e970a0d44f624983d2a25f1504897513b82ca06727dbc41f1f6d44e608c8e269e030a8c78051378dee37242b351359ca60e92899c4d7224944c60468014a25f135c10489e083cb079402d512d8e6e44ae6df8e60a25307b40ee82a6a24f1bec6fc4f679a42135c10486f31ece2782892c54113c1448e6968bc0a2430d0c12c41978026065a09ec13d04aa1dca3a0c20d0e81447e11d8f6e83bf3edc38641a183be068288ec10b085211a288dc42901c9446626b82090ac13e9e3ad8fa71edd445e018803d075544561268085067e09fa774c1951dd1444e0cc8d7d05053aa60058ea89197232c1cb851aa22308445844d259a4a019209dc0390275443e1b3832ca21b0ee42b94e6d9cda)) (q (ReplayFast.packedGroup 6 0x1d3c35986f308760dda0f2c07306e644d4062801903ee080c10b81e493cf01cc74d8bc506e602ec039917b177e279c5d7472986f23544456407b817601cc03d87291d3617e453a8b588e5317e42a091252282135c6ed874b1b9203ac07a8eed0e2a46747aa87291545279e20c81de817701cc74d89e70d9e32e457881eb00e6279c12586cf170a449426491a7235a46cc0418281010a00ec05d835f06d60a9a8d9c6270aae190430f824d0c7a234c2fd8c30a35b01cc57881eb170a449426491a70d9e32ca8d3cf3d026a129486e813b0012004401d8e37049a067415382730572056a4f3caf100e60dcc4f39135234b00c48838cfb049238740a2807e9ac7358c67d51a380623e168838f8493cf2e14039837322f6279c660919f192d279e57881eb04962e142a08e9913ce30ba89bc3671bbd2bc60398e9b15e21b3c5c2913709ae449465c513795e21b3c5a84af180e63a6c5c28af1224a135c89b519f877e439a578caf11629467674c8b46a26f3a645844b8580e6080c10b807b03d62e1489b825104f92e160f586cf04962e1289bc073040601ec0f5821706e644dc89a8019018a0796018910717060d9c0f2824904f144de5e2807b226e2ef28cac49907a544de101821703d645f42a080731ffe38c489b84c922bb0de437786f3236e465289bc19922120a245c150958842077a5b4c4d7099e2da2716c6271171387e2fc91409a0733244ab839b190920e608983268eff348c226455b8b42186203dc215161501ce0398e2d212901ce03d8073042e28d43bf8c3b1072133c1bc86f70de637243888fc9185e156c3678b84969b0fbc0758d9a8eff42546818073169a28d484a8e1f099e0de437c86870dde33f437b8dc906ce080c3bf86cf205a44da8a9c501174544de267891f0ab6245270fc4cf06f21bcc3888e1ea12b01ec5e0455b8bf203ec2ad5059807e103c1c7469389561a4a464c5f7117712ac23348ad8a82157a201c567115a17dc32986510c8e22ec20188c9094a35d46b883269c4303e461e4d0381d63b723bfc0251dbe012406081bf0efe054a5a6c07b169a2cfc69544478832111a59fc4d7167d2d365a6855706e645ba5a6c215167f133c588455b8ab6157a4a2c56107660f4a0efc1df1eb5240e34186971699173e2498fe880f728d403d8203042a173c1d1890313020d9c13f8283047606fc47c802500921a0467e8d012129240e10b81eb04962e0a2e7c07b042a28d42e7890303ee1cf610b82150406431459345cf8b9e251203cc3c31f921c5c03c45cf80f6085c1018a3503d60e6c125827d185e2e0411d8fd080f728d40398b3f00f63884131873d07461b3c2e783671696340a77ec3b5088d340e5ac83cf11fe018434590588b9f148c2ab861f1dfa449468184d70b9e23f2891cd93179d1cf65a583a30af2148c13188ff00c21cf484ac3971675413e6c98b509c432d2c5ad4b3f80e62f1c59f80731c413bf6291895500c21cf41cb8c829c4307ac12585570d9e187c68188211bcf17e45c246938a82158c6ed874f01d61bcc77e86929a0717ec4104b3fa30628d253ac4d7226e34824f3c5fb01f2376a4a2c07b042a251451a89039612085447c919d1205251603d8a35175e07ac48989038406340c7df407b80f6240c8d48b4b1689240e03d91a28e7b0f2439e407b80f62eba43fc06111ba3b7a2e7c90300c10bf62fd80f31bb5092e1b391a680f746a4039824b03d601cc141821b00f5092e1b3807b9506295487385fb1bcd01ce03985cf06de092c2578399146a0bf41018215205a0a0c13f80590476057471080eb023221fc26783790dde33f403d8b0690ff251402f42fd86de12bc1cc82fd099e0de437786f919fa381403280eb02ba056402c8119050208ec4a5807b22450bf617e8399095e0dbc43f8059050208ec03089458d121a3467e86f31a42340459f487f86de057471080eb02320194344868d19fa1bcc6908719167d0bf66c9836f205a086c5e084cf06f21be47028065129643fa125c5cf04960bf443f8215161208541e19013162121fe8c883c320262d2c5aa42fd849646942ab824b06e6173c43f83790df238141b7806505fa25142568d9314e92516075815d1b2603e453a8c2f0c22251217ec55706e6173c43f83790df2381403280eb0de61c4437b8dc906de28ec6938567076617dc1e98493088605744a28a36849701cc2e7836f03d240b4140820304360bf41258c2f176a133c1bc86f91c0a227e07c8064849708ec0f4806107861a248098e9919fa2f7403b8adf0496008c67d8dce85fb28cc1b7807303d240b410d82030b9e279c89283790dee1be43798dc91c0a1c440328a3b1a4e159c1d983d3145a28fc24982f105fa2b7c8d6889e93cf173c2678a3a92070f3c01286890d1a33f46d8807500ee279c02340739c2201ca058c0b102b901ce2e78903146a01cc26783790df21a1c3778cfd06de38b4101904f094e24440128049037e09ec11d8077079a2eca827c911099e0de437c86870dde33f401280471dba012406080eb037e055c3bfc77f04f52516827846a80e72514101836f176a12bc141827f037e08ec48c80251d1a0124075868102b233f403949459b260dbc4a284af22a6252c4ad494586de25148ae8c9c816302c40ac504fa09e19c2481c5cf06de46cc1e19013236a425410a919f1205) (ReplayFast.packedGroup 6 0x2032039c07303ca382c03981e50062441c124840300e6092410b81e50062441c74886e705fa01ec1e942fd887a0bf21e9c6e7042e01cc0f28e910e522ee203dc0730dce01ec0f28e91042e0f4c1b782490062441c1e8872916d20de437b86f90de63724702871100ca03ac4a28493235d1b9e10b807303ca3a4410a873d017606fc05b874887a72f8c1e9875917bd0f4e10a8b16842f01cc0f2803107a601fc37382171ca6051470e46e786de387210bc07b00e6079474881f707a61b9c1018217220609e21e9c1e500e60f4c0188f851ca51746082815287a70174039855703ca07dc03d8e910746092444386e706de0a0c11b8031220e0f4c6c98cfb0ba22ec21e9c07b00e607947648e9103ee08ec12488870dce0dbc018910707a6174c6e343d387a61cec2569122910f07dc10182170e7a440c71a46e7962e44cc5f141e580e60dcc0f282511ede1b9c1d547079ee625246e346e780e63a6c0f242fd80e601ec5b483790df2381403280eb17c60dbc257815902ba04d439d82c71b8d07960f2870700f6384466741e58e0e1b9c8be80731ffe1c1c17e81e5233e2f5a440ceef0e1919be39d866f1a82166431f443d80e61d642a086cf16aa2cfc69086ef1796220421e8ba691033ffc3ad8129157e3bbc5e947598a82349a3a7c43507751ca66958e9916911c1e3838e1100f62f1a383c2fd1d322eba1e9c3c1224a132429e84ff22e61d643ae8dab0e2a45041e985f7092619c217ec07b04060bf4383869317c51b9e3738bb88e0f085c10180730492093405d870717191b9e5ee8d2d0de61c44039873713c22eaa349c36f04fd0bf617e807b0406085c881827e85fb150410b8215040601cc11d8249049a0bf434986e70e52133c1bc86f70eba1d3c1e38d908e9f1c1c5c0472984062e24383cffb1b8d1b9e2a08b1111f23774583469380e601ec17e86930a82085c10a82031ffe1d6c0948707099e0de437787290dce0f2c8768eed1586252c55d46e79ffe1b9c5c34729961e3bbc54d470784062e2458886e79ff64422349c373075215047ff875b02521a4c267915c8d272ed45e99095157d0bf6039824d0492080c87e407b85fa01cc01891071c16092403d840399f63baa03dc95100e60bf4705823b1f0e3a44764807b0aae0dcc27c86931556100a349c21501762c3c54d854115e10bf6039807b06e60bf41288f6f07550bf60398aa30dce0bf434984cf06f21bdc6e485670bf62ad42fd8249049a2e346e3836704360a24394469380f62f7217ec6e7154601cc4a8807b0a82449426787071ede437404281290e9e086c44085fb203e0bf456e8af3078e1a4a440d125099e1504569474f80e62a8c3738707010a04cc041803b224a132453a8e368e0f449426784c900e6254403d86410aae093457c863d0e0e086c367874f0c3e17ec80f88d30c4e3342383c23b110202040948b630bf61c1a440c6411c6e3dd413a8d7511022224325888696c71504094812f00fa2b4c86d8c7695f309341248a75234d1d3e89284cf187e30f41e5874e95a730fc1a88ad28e0f15048a08ddb0e961c1c63a80ed15f11b9e3738bc4956b020c042803b171a30b46e647298bee17e41968113179d1b9e3738217154601cc4a8854116c6133c1bc87290dee1bbc2fb85f90eba1bec78b808321ba021401181291bf22ad47778ba49e2f08ec63a8f17174a43ac48b4f179e7a008c6fc8b811746108c08988ba96c7085c039807b16c6020c042803b02662e246e38c2d83ce44da5b1c217040601cc03d8249049a2e246e3836721b60a2426487290bee17e4196811317951b9e039807b1ffe1d6c08c81290dce2f745eb8ac11a5a10843778cf91b451b9e0398f6f04761d6c0948fff042e080c4a8807b06e615045b184cf06f21ca437b85f70bf21d7463a8b87179212ac8c5811308ce0f8c373910e96c72f4c55f8af1879645a463a4aa3954601ec2ab837309f22544578840396d20de437b86f91b9238142b3806501d617ec5ee8641171a0d9c2014af1967e4492555c541224a135c2678b6306a22aaa551caa3042a2bc426783790dde02ec37d88f921d62c1a578c21500f62c42551c21500f601cc7ff8f6f01762c3c588823b0a8231d484e8d2c92a32a8c4a8807b00e62bc412889491ee646446e3836b03ce0a02578c951177201ec4a88aa3224a133c5da4aa392a2085c6178367042a080c039827f050609241268b0914eb079c6e34749960e1d2458849e19ffe3dbc1288bdd22922f5a4a8c07b06e6254453a8aa3074a01cc7488ec900f61d6c097813d16d20de44f086f307661c448ca8bd694eb01cc03d895106e6080c10a8a75185a2bc253aca75123a252478c88f894eb0dcc53a4b859e2e1cda4a8c07b0a8201cc1b98a75170a44546938951226a0e94062813ca2c317ec8a05115970a01ec039837304062a8c616d02d22c244d2551c07b15452e1603d8e9915e30dcc039873d154602dc1d24aa386e60eba53ac043075d279e10d90da84971d7438a8f5a83cb3a6c5dc40bb842a2c5203dc0bb00e601ec74d81e5178a01cc0f5824b13ce449480f874f09920f1c1e591a7072e30b24f3c203222a43ec13e82491b8d0796039807b1d3602ec1cb81e5178a44943a784d7078e2cea0f2c203222a43ec39e81e31b8d01ee05d89e700f607946c9474f8bf215048a08ddb0e96)))) (q (q (ReplayFast.packedGroup 6 0x2452727c2b922bd38d674380469c3f132487946cb9eaa1b2c70f4e29884a42b26eec0b71225376e11184e721ed37361c283a69b7f01cc4d446d580520f1e1e386d49b53074481b4d9b8bfe30ea296c50103a213442969040809700a40e8804b1bf133c62df829497573afc4a5472f88421cbc6d1485387422f0205bc0b710a62eac00d8031010200c4883812f0ebe33c47404bab975636461c283a49b0f06d40b58eaf071d02de05b8d83873e2e4a429c0b7172621161ca8ba082ef214c4198177108935065bf821116090d8e111836297570e8405b8b9286eb10e41ba40b7816e08045858bab1d222f125d5cbab016e005c792913297572eac5e14d25a16e3482683c3c1077e281205bc0b713512eae05b8fa5135127862b985770a9a13ea05bc0b71be21b3c7c3811913c12c460768ad093c32ae47138bbc827b04bc09e40b7816e2a8a33cc9e11621174609485d0834b16746c340b786e606941d2910906d602dc8d8867892830844585467986e606941d28ec90eb604a408c8bbf1a0e2ae2326c4570ae906967648e9103ee06941cd8b87078a2eac1018679050619344a084c906f21bcc3889195177d19361b7864d22052eae5d791a5175533c68d1803100fe05141404c7785920a9a5d5c0311d223b241cd83c517560dac87d8081170e364c0948cf100ca1a3434586f30e1e0de41bb84c907de2ef4692814318ee115c8794d25a27a05725d5c03117560202678c0f901da2b3a48ec6f11239338e2a7863898ef0eec2b58d948aff1d742bf4bab825e2eaa616c0e901c6041416a4bab806231da5d4c17716a92e265d48215160d26062cd855490fb260443e8b8a95a70fd465b4ac3805e396a555c29d0191296e0f381db054d27861088b88814739ec37a8d230d460fd4713808b22f2046481f80a2800300045e0491d86f213242bb416f82260d9c1118617065a43e483390c4800300041d1816e8cfb3a145de4679a22230ba326c211162d078e3878f5a82df0004551816f170e06940f185659b262ef20f1ce85186208445a841a5843e34920b7caa3000228d48c18b8703ee080c13e816f047613241bc86ef0df233f47028e4f1a0219320b7d0fb0aee09f4141860d06be2aaa05ec3bd07a902860478400808b3ddc0db82a6800328d40008045012f3a144a640459d0a2a8c0398263004a025c1018c2d008a03e426484e906f21be43438fc11dbe06fc049867d02de4314594409780c23f0c34680bd0cf101167428aa300e6098c61680ed01f230c407582031a2615dc10190c521f60d9c0f581e31b0609fc1918abb059e0982000c6cf000224fc022809700c21a3437983791f8601cc13180bc808b29cc000c0972352025c2b288e7012e2a8c48e8aa31f8601843468db10d161c3c3798379034a278471486910d761a2452a8045050e000400181711b690116551821f1439000689f81790002011405049e181da03e45088a5b12a310a468c491d80c21a343798ad306f1240e30684ad21e50696030868d0de60de4264868b0e1e3f0c551807304c6088c87b8af10aca3fa45d580bd8b6201843468db1034a1a2204bcaa319e201cc1318097017a30bc07c8c2d122102f604b8aa304062b0c8d04097954633c404b80bc82e7242c10888f8817b3a1405e89151d0a01cc13190ff185902f61018aa3017a05cc02f8edb0d1613243878d131eb624720b9c0f9121502f60398263185a0f0c05e84c912060de205ecaa3040615dc6898613017a07ac0cc8d7d12be0a4205ec2031a26278485c9100812f2a8c67880bd1d0a0d9c4a68e850406009467180eb12a20de41bb809b012e3b7c7ef86830476001c13d817303d62c32692c1eb09d2444c7314cf1946633c41018d2500be3b6c569c68b09921c3c6898ad294b73d6c52d4d2581f228b2678ce85040629e4561c3670c2e43e40898e631ec6139488790670526257e13d829d12bd02f687c8ac30179338e1e18e8d00be06fc344827b19fa426261fc577221a2b0c233441d877a0f541de870f0e1a1c4434586f11b62397c741837906ee107443fc5b107e21c0a0d2c87f004a3f04157913f02e20692616cedb1b36017c3468db10d1216c40128e8d1dbe44fc0ba8c2c9207009437c86f10d0e240c76f8fc102de024c33e4c2d818606924a8c0250dde1be43798cfd0d0e1c444a84bb981360dda4a0c5770ae2344c141827d0a9a41ec4a049639b5241ec0ae495f853609824acc96312b212644af46238c46038a5d5c957093625325c3c1f716d3088c8624b6381fe349457c4b49893617f48464af98bfa384a2f5d0f905aa17ac2a7856e95e3088c7fe4add877211a225ac3c1151d06960d284b509b12b4e7ad8a3e958703ac8314ab587462e22555cd130aee437c13040bd817a43e2551c073178502f605e84c909260de46df8fe894eb43941bc49e18992080c1e18d1322023d6c81e870d0e2205d48dc49519dbe0f0c7f480750182124c8a5494b8c2e15d24a2cf130eed221e0128fc107863c4c03b474999fa1dda39ec0f515351ca61e78421023a3e8a38ec39b17411b9e7d58feb0e3234040d68ce30e3a33c2331c3410b1d19361cd8c28887b0e8c5e0440381ce0f4e04785a4815302a402342fd878609268098bc0821b086c0868ea91ac1085e387868b00be1bc48c641e58a1e1644331853c80f718941aa864b0c9a) (q (ReplayFast.packedGroup 6 0x14443d880e11ef2002c0348ce708de30cc07c89f88f6303ac727828d232e1b2a288c0eb105e14423d4c0f914ad11d60678ae488df11d440287b108de1ea2415cc3b18661264617480588e211cc40241bd857206f2350d0ad1be9064e020901080a30ae4064819305720a442ce80910b860a3402a805106be1a840c180148327064c100828c83270ae414885c30b7216642ce828d03264694840815106be05140a5836f2236296c7bc80e50c76212467384f5040620ac17f8cd5140e364c6354193a34a0ae40758193109a0a3414881450b860d7c52d8848909b03ac426815101d6393c365485182a2393a424c0e11d520a32400c165033506ee2e18290832703ac0a8884d1c9e46940dd827302a20d7c0a2836f03261b2e42486cb01f62c42365c84912f9064e10180eb2102446c0728f7907721d3414683dd010a21342c78193043e20dc400885101fa30bc61d8c370d962722428c9ff13f243445004801800203e4400484d9caa0a32408c9c701f630f2400cc2101f626fa3d5d02b1ea111d6408880108ea1eaa0ddc52320be06ea419c85710aa20ca40bc341231106ee40b828d109a09f40dd81931029205e40b884d10a21f04294c5291035214619e81b92311205e0dd8dc50b86205a426c28d031a20540ddc28d0376076c1af85fa909303e40778d808d430ae40648cfb02ca41e231cc19b02ca46220dec2910b3a02420ddc28d0992212c1af9189037209f410f8191037605140b29081106e052c72a836f02a2148c15c83dd037a0a446be8e4f0b3a16642cd86390a3238341c580911f261a84426882b05fe31ac66f884919a91a8661d8c37185e30cc26784990d4222fa426c0f901fa27f426789ce909721c443988c4905f111422187f8905b0cec16a482b905620b4425847510a120b62398471109920ae416882b08de20ba8d3c03b0101469615c833b0522166416a51a38a221e6421f87968a231e843ff8441101d06f60de85110a2e0e928d0c38b082521262ff80fd07ea21228cecf7b071d465e00e8068a3231cdc7908fea92b7106424a895aa31b154c1dd4fc5805e3f146fc4fbb9b0a3d82677c54b129209447928fbb010a163c677856e9d4b00bc1e48ea4a317175469b85b30add3f961e186ef0de633f437d87110e323fac23883d49bc717b431b4b4d884618347728b4d08cd256e1fa8fb4814703c405144158eb6020401c8414924b249458f8fe5120124964928c130396256a492c1cd03a22492461c4d709a2317a25fcde318a905ae25f816a8e9f168c2cf8434898b05ac2d1859f098a1d3a438c8c310df21bc2928870918714ac29488c2a30f047443b518383a23a324c3c9871f5545e62c7858b037214727e2cf211f9133de75d8cf71fcd122e24583b91d6d156620c83cd0ab1021e12a80869ce70f941f180e69bcf39cc2834d679f8a0b32449c1a704ca359a15bc2b7051d17ee15b82a6893f14c469c43018602379c61b43018bf6127a177c30105de224a44bc2e105f60bcc44b516983963f960ea8b5497173f945c54b6b840e2daa7fdc20f230d086e10d8ffa919706e44654763879e1d8a8a4c4a3229136662708d9882c712e40b1515f843e398a5a7c3c9169d409e1e590269dff0ee477f515d8bda0eea511ca2320ea02128a5c1290eb5452621184628dcf33f437d86e6a27b00bc3178ea58b1e162c11d84ff1d4935a6345870f07b52e2e6b48b8aa25744ac1eb513789aa29d289ac1cb00913c6626d8f189b33059c28a8d98a24f18348868ec4a2471abc091511583963f02889c3d71e4e3b7a72ecdb10de639747e05111839634223dfc5010f7d440e6c28256a1ff143c87ecd1921cb162c6c2874ca1c3168c2cd83fe9e0b449c37748b9879e3c121bac4cf0a8236ac37886b506ea22b245bc5f91b3522a645b88a90c8e22e2806cac517e204745214b5f840e083c5af48afa14a0962414cb3f232d1fde19e834902b51fd63fb88af0fea192c4144da397da0fd4602427584ea0af48ab45878b0e06e428d4d9d9b4636748064ec58c1a3b1286fc4c91fed3e3e07e8f8ea1b715043a04f0f821e3e7a5f2c42b085a0ee43178f630ae2162c3048f0e963308b4423c60f1ec5210e05b8000908321041058207164921065f2821116310bfe42c88570c92213a17ac2f505fe211c42082e11085211e17982e7108d2dae1088b6a938b12646fa497d938a03c44be50ada15a32ec24a8c988feb190c3fa50b780f62042856c497093232426faccc31926126c6594d998a9a131a555c2a51555122621184891b3237d2852c0830692020284ec60d1ec542160129084a13316dc2ec4f578a962e7267acf5721510ece10a8cf50766439a068c6a701a142560878ed6a11b0f0c3bb506382063b52820c21f03d613a40cc503f8c2e462a80fcf5b0e2e38ba7cac10f1f2934d60e58d349fbf152c7af4fd3816e02227dbc1031c2d3e661118f9880a71254852404f80a6013c00a4fad9db601840758fac9f47139c2b74753845213a43a94f8583aa34223eec7dd0fc60bac3fa489585ee0b9444a4f2584a2428a788cf110c2615da78cc4e51d653c5e1dd8eeb8822168479b451b8982146a757c5631d2317fc5c14e879b7a3f0c2208eda9d073edc3864e8189ca3f4a0d8c1b11cae06d40cd4701842a3a622bfc57f0e011c2638487129cbf3ebc8704e5b816e) (ReplayFast.packedGroup 6 0x8147eb42b586760ad41838370861b0c343b746b18d621b1240cd057137e03bc4bf4663867a198a221c81908850a6605682988d9b28bc3668b6c9a9b0a746a64d81908226fc4db8205132135ae03086bd8d162d3a0ecce6f0a0d015602a86bd03b1001600281789acf0f244c94d318992431a67cc20321f533be1fa8f7e99cf07543a84cdf821e01a2351c0ef0d4510b607d8cba832310b48c641838306064400a47c78f8e1c3a66ac08f2055318614e8291205d30f60128e66968f10645a34bab8832125c8054b67877e46525afc96f1ae6162a5a6c0fb0e552d1e24b872a8ccb19941604b11885a40aa55dcc3b0416303a53ac1b51a72067205ac0b5234127f610782411a6127e66d58725093617e477e8e4288eb206423a89ba844f089c8574033806644c24f0c5311cad27261be85c1089e26161f183fa867f0cfc19e8084857b117c26140b387ca0f8c70c404f858602cc02780c884ef0af413b837093073f64031497d807e0e3a4bdd05713090a3682b828c92df162c0dc858e91b313cc2b848c584220182461c54b0b1522f663088c31661229610389a29147382c0d790a08d9b09045ce420d8d9a2e2c106899e912741ac811488792863462439ce811a3121c61148baa90df0f0c6de4867917a22fc32888aa90bf12b4338485d895a41a2426c84d1d89216e6dd8ece90af34dc845838290ab36ec3c3485186d21192426ce811e7517261f785c88aff189c1e585010afe43aa424ce2921c520be10390e6903303b407d8ae4902f3c3468c480f856a0af40ce48058406439a2afc6f51a461bdc6e480fd0bfe11341da855e900310642fc8ed88fff072c3a846a38116107c1fa8e7b0dde1bd467c86a31a463e423fcc5e91be51fae150829b03fd1f962648a748fc3185c828856f04064612242c485200d1f5e1ab820504d91f362a5918a8e471be434386ef19fa221a224c3f508921c8c39386b30de614fc7348dfe8f8f1c9435a8f5308951ec624a84191e551d5624a84191fe507e610781f90eaa38143c347af892a40a23d6c20903961b1a3d4cf311cf91e9e345849315c5120e1f3848308691e9638c87170e6d03467f3811d0842022c06886968f470fa41c7479f88160e3a3cbc4a116991e060128e5d0d323f823bec1d50d8d1dee1e682410c4e16123bac025211d1db67208fc08ed73adc7dc4769899239f22a3c5470a111d460128fc10d2a343a39cc4191c9617e424b8f430ea11cd62a590f48e170f741288f6f19dd19a601490890091068e32281a28cb7196c7b042c18582175a2dcc2c10cd2426218fc31f1aed035e2dc9060817f035c6db40b9817e02e236ecde31afe15ca36cc5ff228119fe1f790de8b9313242e446398a820f3c3854629842644ca300c4ff22e5178620c84950e55177e25181351bed172e88f8d32862f21bc3e14315821e356a158c7e105be1faa0d3c02507860f5c7b280cf207a1c340d382af19fa224c03a86bd00ab0cdc053867e80a3054402a8051062a0c5c158846b0b860df4200842508cd0ac602a85cb00a2054418a831705622ef22e5c37d07f914a6294881e8b9336841bd45c79e1600522d7c9e109f1049609289a88b5b190c3e345a98c861f5a2d3c9ab16ea081c586444392fe03c44e74055a036014418980551f9a110c24ec019093911d6078897a88df005c033405580a20ae402a85b906d21762067c3c32225015602a8151019e11bc028836716e9033e0288315062e0ac202ac2b9019201441ae831300b2015431c8051062640c41ae814502a2169c23780cf062a0c1c18b82b9052616642d485ad0c763de415887c90f1a11d43d345a9856216a22d6c2b10faa1f4c3eb87a70f9a190c0d145a996be27f410489968b4f0da4028451188521094048446f82a211ba092c1251ad511be80d8051062a0c5c2358fcd06260064237849d83ba2002237c44300a1111608e86aa88870d7467d42f1877e44aa166c8d9137a07444c642b18a22468a14bc0f101da2802146c98313d906ee5b38b6516ba2ccc80e8b46819f014418b83130aed014615c846f00a20a340ee80c880a335f415c80510b720a42028c051019d068e2ef8473067218a2067d1a50fcd01460dd82b900a211bc150879f06e219040a281a3088a16bc17885e10c021dec3ba876d0db20a5c06781450f590a5e1998780819f1e5c2d68297059a033c3d241a382a2203c0a287af0f3e06ec19980cf0f8a469402882b908de0a840a2814b02a24204235844106e2068c14885a70b862aec220864101c2002c007808100d22064412852b20fe127415887690cfe047c3d4896e837742043ff815121021fe43cf82b900a211bc15083710c8205148d29081088606ec42f88a50666033c17885e1059a1b743be82910b4e18020ddc79f08860ae4028846f05420dc43208145234a42042d485c70562172429581bb0b9618020ddd081057206ec45145c98c82110c2d485c90ed61ce43f2860185e218022e3c85d10ce0ccc06782f10bc2359c300449d8b8e1cd424e479f82961e7203fc03100fd1b365f386cd186d1e663d087a30c861e7a237c14b10a211ba3cbc2b10b5911be3cb846f1ed61e723cbc46f102e0db40a590810f2e052c0a887a11d561e6421f8cbb0c9e191442d478b8f361e7c295878a88df05440759189067e205c8d2908105720a446be8e4f0b3a))) (q (q (ReplayFast.packedGroup 6 0x1d420bac0f121023bec0048ed501d63e541128fa5121a107c1de8b0517322dfc26c8b971e7a28bc2b38b9f02ea14ec79640f196e62ae416580f10552178c33a8bc31d0628d48cc8bc48ceb0ef439b870f1e3614fc38686fb19fa34446808fab047613fc2c68bc48bc73e1448942cb9aaa0aa2078c2a921022dcc55c8d551db203c41654227821e089a078c3bd01e2107c18a8bc307ae1c3c3928bc109da2e0c41b85ff1c110b2e0b6808b077a24345cd80290e6e3a0c3878d0919ea3c6c00381c5096e19d43a3850685532dcc3a0908111de1abc154823115650aa63e38b0b0e6e1c3c3538e5101aa0ccc1de8f1b0bc603c404580170e2a374435b869f039a342c16586db0dd61a7c35b80171a160c5482c8c3704de391c4fc82a88f8f1cdc38786a71ca204643e38df1145d1f1e1de87370e1e3c6c29f870d0df634447e88fab1d6a2e72357c7c70d5e3e1447c87370e1e1a7c35b801f011607340788d0b1f0a0c5448548ef8e8242044778b931c8a2a9400b87370e1e1adc34f81cd1e4a005c8538ab09c8b2c2c39b870f01e2022c00b86b70d3e07346858017214e2e0a477cf850f8e39144774f2581fa081414380051a1539167c288f90e6e1c3c078808b003e3e1435b869f039a342c853890a9a1708141438e468f8f0f443a8c52320a91d065b98ab921022e4c4298b0b003e0c54035820301e2022c4898b830396342c14387c70d05113607e85ff0e820ed422641d98a860762357c8ef22222a6a118c315046118ae2ff8f4a8b2b3c94811435986b218ac72241ad8e3234047d58feb066e06b405681230b2a1aba0b8c02906f24224003817116ea1d447c844d9883e1362844c70f0e6d37361e88dcca1033c2c5de507f923244b447c5079909a2902835cf0b121a2c148888b6ca0d3230c5cf862f172d41867c880bca0b308241028c36a0ab0e141d446c5a0aa1b145ee87ff12314156017849b1a1a2462362c57912322f7c33d86c5203b408c5e94d9187a236427c9c08911c53e468658f92949f19ec8114a25949e23ac6858a249e0f125453d450b83223e4430e850b1e0d392e0448a349c8b126c80e49f99b56392c72289f89dfb17fc77e87409d5f15047574fad9f5a2c32823d111181940762fc86589e4f0f441d6457b8742244a20dc54b0af634647938e81083540461e883a4a00f152c73e4ff3811229fa02ace5d1a4a01527edcd2514393f5e02183a69f9b191c4114d0da08e44d2237c53f1a190426110810908dd2cd65128fd316693eee1de8fc69f5b3eb45ca4fb986e60ea236cc2130db13ebe2aa83ba80ab00bc7ad870d1eca33f402a87189f5b34945e74f9386ee0de468586e70d013e462f48574984f08946134ed990a62e4a68ac3d122f915d668a83ba860b081414385fd0609122e38186b48837185c2b7401b803607a410f8e7109e60fdc79885750c0a3b62203c3bd00c236f4344849309150e1e3d08cf10f2109162a0802f077a3d6c7418f650f621c3c386824522a233f437d841b0e320e1c056840702453dae2f484349c3f185c61fc3bd187e080c7e18dbd1f5a0fbc2498e1e987f247438780bd092630fa7acc2291cc534160f480b7043e13a47a0827d093a3412793cd191d023c9a7aac4d51ea708446944e839d063d6a72ec3c31cb93d2e39b84d122b13d0e1208f649bd312643eb8de907b13c963b2870c8d8b152c36245678bfa126c7158fe8889b0ef41eb870f0e1a1c946d5844d08961b9c2b34eed9eaa17f424d8e2a9cbb3f6c3b34b858bea0b62439c419092a112a3e3c69f0d6e391a369c3eb20551b0e2a58d191fbe21cc740850b0ade39f47dd88c28af73c94285887282eb34243e881751029140e387870d0e221bc46d8837906ee01240b8913e81a303bc06841cf877a1c3c3868cfd0df6340438c90a91f023424121857b048a02b40e786b51dda140a33dc029077a1c3c386871119fa1bec6d88d010e3242a47c08049035a0cdc05681cf0da61b5c35787470a0e12dc35a8faf083e048a297c2251e7d140e369841f22450ace7df87a5066e33d428180291eb21cdc3888db10e2a19ec72e824703ae1b0c02682b30a5d1c6e1a0865f1ec1015667a81ad1a12033c1578054880f1abc38d840689b3408c24a87c689670ef48638f7f0e6e2e1467a8d09096616c438881a91b62136415790aa9e77108c7a54f27845e3d42790c35704dd3c368638f7f0b623a5a785c3bd19dd3c26793902290e7152c4398e949c9f029c7274deba2ce0d5c6f54ed9833606640b385c50b490c760de822e851f0c741474e3d8c1a30fc1018d951f5a1da61dc87688b83170471e4ead8fce1e7417487de84bf353412f474d8e9a457431d4389877a0e2439b4e69902a14ac40f4e5d8f4a46447e880ad1c9d180601e8f6f047618041c74e4f866e416a590d169183207540e88b209c870da43384db39b66019221fc43f18a10e2679083889c8306bc2c64e2996a23a144ca49c3985e36f44e14df78e5a19626fac20b13b135467848d51223137ce88089b29b772dc41208a329b6f0a7c15281fe9b432fac26b8c02914702dc451485d822621724e2c22d21ed1376111905485df0bec17744898c8212220dec4dd1d5902be05781bc8a27010428946658b661992242c3e7090917360e985cc8d8b0f2489e44a1853e4162244c3d113890cee2508488860f) (ReplayFast.packedGroup 6 0x3fc57c411b997a43c466440f1840e126c43740079782001c065c3a11725018e02489a8800f001c4918063000e3f24387868b1d9e23e2031c0cb000f018c00380eb0ead001e03180070af20ef408d8095182a2fbc6098f3f040603c208dc02f077a025408d902307aa124c24d8ae3181e1a2c7be805f035a03fc3408be7008e0da4802411b877a1c3c38687110cf61a2c67e8db11f5102561de8d090e6e439c38682651f79018e02489ed0af2012439b867b1329001e04a80071246025400380cb01d6155c1de820f00c61a2c38783d9122a408c24d8049123e1f4411c8319064211944a740cb8092237a003c0eb0eae01244dc85792222046c065800681e303c4030409592260ef404a81d9021205d458f8a9d0d7a3df20ecc0491372046e017857900920ef439b91111eca33d438787150e1a25e44cb823f047a13fc78d872d19fa150c2a28fe70e32141c4cc811902361d1c3a18e230dae1e0c1ac899c812b032c04a41718092265204ac3bd012a04240b88175842a03c47ae4171963e1af47c140958af2012400391111371001e024898d132e1cdc00380cf0e1a02542f181ac8213083c87340f18f4e36f2061cded00163e84059c4291c99012602480f1227228d202ac53f1ba9012602480f1021610a43d2811901c6002c7814007877a00bc1eb870d19fa01d437d8feb015a3eac3888db10e1e3d9411e823f22223b7c00380c309721dc2024cbbd00aa3edc024405580aa080408480b300aa0ef402481031dae0912084c0b302120ef4809817116d9024e049800682e33e1448641098166012489c8109077a0f5c38786f11cf628ba084d139077a00bc7b2810919de1b32084c02f1eca032c2bc810902e2459c8118c0f035a38043778e7b17e105c638786f11cf62db2084c02f077a08fc11e83d70e1e1c3438886f119fa1bec6d88e7b00ea3eac7f5890d015a06b47e081d90f6102ce0598108811f023c07440b381663edc07840b380aa080402a82270166012489c8103215e080c0b887370e1e36ac48580fd0bfe058c2b1846f122d05c67c28cf51a12149c1598a2a82c7106424a8e2b204502ce0789139146a02cc084c05501e2040c0b140b381e2040c857820300aa089c5b981711705015602a80f1227228dc08481750166015407881031c2e03c40818ed522720a6453388eb1cf61be437986870e2242ac05e90230182124c24d844c85333eec14c444d82aa0574096836f15210a660789139145d0426059805501e20ef489c810882eb03c47db80b320d504266778a1a816703c40818d5a80ab03c408180b31daa01540848d5b053205d489680f11f6e2412084c0f10206356c14c80f10206356c76a852309f20ef408490131729042607883bd2026356c58284d10f36243407e81088533148c1e8838500860ea202ac0f1020602cc76a8055179a03c40818d5b1daa0ef4122ccef173505d60818d5b1daa315a02ac05502ea03c40818d5b1f5901560ba80f10166032c02a824505323494226429981e2040c6ad82991eb61c3c6d586d9121a04260848b7e853303c40818d5b18b109160ba824516b1015607881031ab6032c14c864d00aa1132326c0f10206356c12283bd0cf6459c1ea902318e2124c79a8c688533193402a82988c9b091459b417582ea15e407880cb089a03c4315c1031ab62e4a226cd210dde3f940d6417596a203c42bc80cb0532040c6ad8b2e816703c405981750c56113214cce7b22e206b437740b38c560a64059864d180a19d482381cf1eb519d61228b228c9b18ac14c8c050af203c458e867b22ce408c6078e01180d18ae315829883b3074c0ec462ba2222c2a2f1c0930ea911367db8908853303c47db891282e30ef41eb870f1b5600bc7a1844c816702cc0b88b72835b33f437d81ac82e300bc7a18bc4816702cc0b881759f0a421c5804171816603c40b88fb7123603c47db801f214e242439b870f0d3e1adc47c8915121607347924171816603c47db852302e902ce0b880b30532302c00f857901e2040c77190a70c562f2c5aa8a4f18310a660b8864d178505c60598579053205c45fa84d99e1630520b8c0b30af200bc07883bd1dc6178c6088bef163e140c7f283d506ee0de426c81708533178c5ca8b0d005e0a622f1c04320d502ce07881030bc6007c7db8675125624a42a590a7016519d607885e31f6e246c326c0f102063edc00f90a70c562f2c3628b548c57152c059c01f09ce3e8c1c185bd01660ffa2f1c0f11f6e0ef42f18f7f07ea24522f1d06b12691366373809506671a0485542cb816e28d2078c0f11aba03c44d08dcc8553152c3268d188533140c8304175a0fe24320b1ced71785058624c8b9e81ab035460a40f180922ef206acd55163d012615480f102ea2ae40248bc31a8e080c100801f206a214c7488f4b161501266a382030402007c81a83bd1786012439b870f0e1a1c4435386fb0116394406a833302c200a47948d0919ea3e0433b81c703ae058c14c416191f218ac485404984022c2c4898e8305960124811816114762f743bc8bd282c328d474d8bc4809300a40458e83077a1c3c38687110d4e3c6c00386fb1b62394406a854302c23e048548049008e02b41998de685970ef44898e830cf60f5a154d081172505d6078908102ea39e4559417581e208946a380f1040203c40ba83d11f4a)) (q (ReplayFast.packedGroup 6 0x11c4db406399620de2023c8a5132100a61508d731b09006e2798d12800f059c003801b09da018c0d88029000e059c01083bd1a121d5c1eb90e7037e1c3c3888203033636c40af804682db152c0b6401b870a006c79340938452344a023c093008d0b2e2a5909d21f909e67ab9050848b042448d41b18036244a0b3c01b1b99025607c8b8280370254017801b000e018c39b8fd107121c3c11d84ff0d1601840f48019040609e41b5835f1c7e27a46b140958596006e5b98063012a006c5e140ef98be03fc61140bd87e610ec077401b817a15e400383d1070a06c424e816700360e140038579048912760d8849d00c6001c73884f3077a439c10184b39e6215c224ec1b11726018c1de8e1f20ca439a122c167202106c60d8806301f62ef20b3c21f016e07a400c84e92082457c0cd849d09d635f40b3827b0a42098429e829b01ae2bc42ec41b180c6017c345870f1eb602f605e8bc3000e087c0f4824500323a2c1c283a10362372c279905f1096331a122c245000e0f441c28d05074909165db8006817b02f45e18245178a12e42a58007005e13cc2b78605000e113427f8388883b03ec7104245800e018c122841d0a8612cc07c8be689670ef40038063048a13cc73884b3083a13448734543877a001c031824509e639c4259841d181a13444c1441d883a32bc27988708a0f1d5c03144b38a960a6468c4245848a30342598006848b018c1de84b9048a12e400384f3045212748508a8089b322bc04144b9800e152c73884f31a3211061f1821787fe16f42b7416d84522362066d0571fe102f65c98bc3017a36440318c3f0c26001c0668b7d0f0a221a066c0631c3e03342688f1e819b018c00384e91a26080c78f40bd972602f426c8d9102da0f447f980bd80c6001c6c881f1003213a410b802f1ace46a407582031d52066c0af816d017a33f437d86731a021c647d5823b0232033427f8f5101c6428c56540bd80c6359c377870d06ee02f42208b7482db148c0b642179b22018c10b84b91d0a305a25cc063077a12e4122c24509a3082c5c64245848a36f225cc00709d207c403183bd04521d4c7fe8e3709723a1454444b983e20f447298ec9018a014435084b11b7a1ef413487ec896746645234217800e466451a416d800e05b410b446f8452252a226ccaf00420e0c8a18f2e888f1254223441d87ee39c200dc01b0759104e0058fee880f3ec437e437d833e36dc2fd43198e2e3f9a123c60d200e12b427784df06fa403a003c00700c507ce4838a271d922d92003cb0b000e3ca4003841d089a091c2098319040608445c1846f0a9607cc7be8eb70d1107ce1b3891315724314082827f03e6078412782a719f642d218ccfc5077a36f424a8bc5080e2efa123c3190899048e12386b10245107620e8bbc88cb396c53c441d883a001c1de844d08ca152c87a8b830422439a245c60d095a4434799857288e331346cb8ee488cb0ef439b90e70e1e080c108868b00be03ac89385231706185c869836710f2443c82f846508df3f145e2446588ca11bc4aa90c9129d11be05b8a7b21922a02232ca83016e255a226c3bd105e2dca20ec00708270ecc5e1435b909211a21accecf16d903be1f8848a8117022c07780a48643108c3bc90dd0bbe0eec1268ce2842b108c3bc813b189a177c1dd84130bda3cda0ecc4291c3211640058382839f12c4405400780c6001c13181cf00e6085425981d8842b07646dc88c5039e017c0758007000201cc10a8b8306ce2ef420e8f7d092639d455c421580e62e0c70f8bc283b3001c0e788431225073e5858bc103b208545c983bd177a15ec1eb81cf0cf5085600383191e3e080c1088b8306ce085414143199bba28d210ac1bf1a1107665e0800703b208546ed8f1f04222e0a10ac1d9000e0f441c28fd71e3e08444868b87170507661ad8f1e82e3139c0b84049842228b2003cb7300c6001c10a81d9009238a2122ca811d9232e424a8cc0842b085400381d9048a30fc30b8f1f219e080c10584c91a262caa122c3bd02122c4a10bc3bd0e6e1c3467e86fb1a023eac11e8f0c842b0ef400381091cba0f5c8738757219e3dfc3888203040e082c6d88215048a0c8410b85b1077a0c6210bc21712010c8686784c921ee085c47e424587a202245124215877a001c8738207219e1d5c10a8007077a3dfc2d8824506330fc4220843b0e063caa122c0490b4d08561e88e5d077a04241b990e7040e2cd486784c90416080c87b8b02800f012410a89b9042a001c6068245042a3014159cf5b0e1e1a2c7c14245842a2c7410a8701048a0ef46058c0909ce439c101821121ee2f9a122c21517d908e63668076842b018c58581d9840e3c7a0b8c7a91205001e5b98171000e2e4c1de81d9042a08e41d082450a96346421384251de63fb414cc4550add09160848cc484733a24489421583b23a244898ecf0d161c3c1d08cb520463b2465e41d996aa0ef404a8b57100a3cfa003c007146905c602489cd009226e402489f1074205c2065c6090add02561de8108800f2f04065800703b2025410a8bed048a08e4491424584063cfc5bd4239848a018210ac00704723d7410a8923048b1a2467e871902321bec1de8f811b7a101423889e3180d08e647d8ffb1ad502560ec80951225076602489b902e301240b8911111ad06b624c886e82eb) (ReplayFast.packedGroup 6 0x152c53e83c3023608ec3bb86970d16018433c84dd17bd04d63d380cb135215e45e0839304c6000451783c3004a3d247f4870f0e1a1c443458cfd1b623df403a80771f82029c19b81c30245032e06580d3877e1ebc4d440cb93521e9c02980cb0272410c4a7846f093604d428780d312ad11be2628922826b04d4664846f1bc904e63d389a90196410c5df803d0eb604e428788c3090e0e3a09cc75b023200f409c8b79157e072c36240cb8f4e26a42a586150936410c7b7823b1bc2303c6038e850c5e162c28a8bed102e032c2ba46c581ea107c6a4461593521e9c82184c516e5178e20284768b13094c4b645439f8225a2281c05311bd11be237822f17c913166b48ece89233c2488a424f804a093a247c50307a9094e01285032045093e7848d1a80a72ebc029825300a61314248848f00a63e1c4ca80b71d92093c5a983bf092a1cf47f8424f96ba0efc127449192a200c405b8490898b19ec2478b3a89233dcc6f884911d8d123e029848f04a72684129448f80a63b2426289a900a61e9c24785431d9e1a3434586f30e1e39841cd8031016e3dcc6f88ec70922407465a454380a602dc5b944919a32109c24282db092113164d487a700a613142a1839b072a31522a1d11f1bc1131605b839516d9124668c84250a963f3c7598e930ade3d8c2e1822f06ca20e2247cf8700a50c1e1838dfe87a708446de41618cf62fda09fcb07170208145b740b5960e1e144d2405380a6005c03582031c2e03ac85389a11f6e3e942a587a707360eec1ca8417016a04fc6178b4519222ff45da8543193104fe09f8b51164e28742b38b5a827f04fc0b08a790f4a32d20b0c16114aa1a8c5094161878644ac5e0413f97da2e5460f8c550a86316a05ac54b07760e6c01b813f0856129c31787371186050405a848e827f152c1dd86750ade180c046c4c5086a0f9c0c94057993a32b45b18ca480a72ebc3d3839b006e1d5c0298057011a434c39a813f03c229f452f8161148d07864b9896712d625c44bb816b89aa42fc5b341619d862872046c08d00ae1e9c029895107361d5c36c8a7c811b25b402bc7a700a60e6c01b875700ae1cd409f8161011a152c30b83c3235242f4863408da1a62cbc62981e1011905860b089cc827f185c08990d312a2401c25683691f9619b433884fb1a7a18c47e7813f02ad015e3d3805707361d5c5c9816120ca46a20b0c9f107860f5c38786f10bc502360b0886e80af1d5c3d380531fbe0f0c4a8839b00ae023442187a5161502364ca912b13e1015e40c89cd00be1a24629876515a9014e3ab89a900a629e47428a5e80a7015c4d487a70eae19ec0b5808d00a5093e2d390e680a70e6c0218053196a1e945a8405387a62d5460480f107ea340c029846f197902361cd82231f324314127875f011a1bac0e7c6a1039d07861038b6c80af26a43d3875700ae0784248839b14fa162450f8a1514ae13540798f528b131b941cd8a7d143a012436244918eae1e9c4d48a5f03c30e6c5c981e10786162424890e68b130f0c5e08589163a2c9c10590e68b132dac26a8e8683c30e6c2c48b8301fe017c34686f303c2210a02bc7a7135205ac02b8e8514f1103e07f8ff080af0e6c02b840f0b1332d45c18b5101f23d52207cb8301fe017c346868f0d161bcc691870f03c22d2466440579c02015c20791a909232dac58f820b1651103e1e1839b07a62d5465e8b6b092a36f21e9c3c3225638a202bce010736015c10180610d1a1bcc1e98cb500c21a3437981e087a707844ad8cbc83c33984714416b8eae2e4a098d02318a502362a584a10262103c28a85890922443430a857480af093c01b8f2d03c21d7c093808d07a605ac02b80148dd7088c12790c51ffa419c37541ad835a32123d4c22f0aed1e9e33d8ba08f4b0f0c895479b840e21ba3c2c21117011e0e14f84108ef319ec63947718cf6269236fc54b0776205c36f47578cf621123aac3bf078629ba3a9ccd50165093e127835f04fd1d4624b874388323e2a39bc4a70e6d1d06803909d0992080c69447378a96386c31788c303721fdc12b47178e1e1c9422347038b420242380c54b17ca0eea375c36704462bc43078e6b0dcf436488746e581fe03d4508463b9cd600a431d8b5e8dbf10ac10bc21707051b6e14a85c509de3fb236cd057143a01243628a2e8167041c05946c589aa34a2237c60f10a10f4e2bb8f511e45029623783d2800b0fd4143800501490f4e083842907a615ba35ec0fd06ae17f470986e506091ac621581910812344a183cd17060d0f4e309860507a638622e4c56f0b9211822bac1910ae91abe2738ff707c61aba129c2531a311abe2738fa320023fda353c10f1da91a1e46e80648cf7001c5d7467783f61eca33ace6b0c9900d6152829d006a02447bb44c5886a13141f580148ce705b472c8e708c9b1d3c21a859d09f517b63a783ba8bc739844ca45d98bca197430e457b8cba3d822a2c69f0d6e3c922a1c1cd01fa3c841ab86df060913ae881858c89a33bd41dd44b995a6315a24eced11ca11106277856d052a0ef21f9c4411fed0ef63e287b705d61ee2129c0311c1637c400b8e1704a60364764812f0713131400a82cd87d602420b3c1671221021e771863b026e021c00780e0854327b41fa89cc836328741028a5482cf45a460081d11635057e8b482cc808f))))) (q (q (q (ReplayFast.packedGroup 6 0x131c006806882f344e402340d981b21d6a098c04700a604c476a80eb0a96089468c910d0bd215c42dd861d0e02309c08181791cf224dc47289350b2a23ca0bcc43507ce13241b9864d1b3e143c11d838f00460de43778cfd1fc2239a098c0471daa03ac023854b044a346488685e90ae216ec30e87010bee309c20b817904f210d41f382cb1b3e0e4c287823b071e008c1548fe119fa3144386813085530aa453042cb808e34642a58225221a17a42b885bb0c3a1c0461385f702f209e473c867485533c1c22587271a4636c43898d1b204611ea13cc54b09a210c474e84090976163411d82790786009403b86970d321c946d88d1b18ce21cc62f427994c2058c53141798a96089468c910d0bd215c42dd861d0e020dcc0bc864d0a1e230c123c53b0cbe0a0a0bcc54b044a15c426483790dde33f468c910d0b76309c20b8e9d0976163411d8179211a28da0bcc5f707ea39220b9c34d1ec1057e32084b081e7139426d80cb9d3a3462055c2df05ca1edc67887c4808f2ebc33d80471676011c4ca80cb0156143c461854b05b102ae023805311fe011c06580ab01e6346421284271fbe15e40b98ef302be080c13c884082e7152c243415fa33e2cca079c0cb008e02ac079411ba2d21f02079cfdf0a961f8484d84c906f21be47028061040615cc16585151d2502ae39a80ab01e6080c68981791a8103ce82180610d121a2c67e870f01e63f7c8d48a2116ce091c51440f38156410c4a88a1b15423f9c7ef8b328157410c39a89510a960dcc05582031ec6344c30984c909f60de476d84bb0dde163467e823b211a28340798a188157410c39a895100c246a43458a0d14321c3c079874114523f7c5b38a20813b19ec029893a808f014c33d8047127602740238502813b032c2a584dd0196011c029809d0156046c7ef815e82370efc08d415f924e23a41e1882e81570274065804700a61cd47ef817301561cd44a880610d1223d4473876501e62e0a055c73511d205cc8d4409d8196254402380531a32410c7ef8417084e109404e80ab077e20bc4908ef3200e303c24c80cc8157032c0299043008e25447ef8d19082e02741df80ab0a96057c49484d51db603cc3f08be682bf152c1038d2b09921f8484d40ab905e23c204ec92711ee25846f0823b0ee6012608c8d9c808f01243b880cb0a961374023809d0156032c02483bf12a226bc0e8815f048e0aa45b387111b62150a154c977230e26220bcc4ef09be221a0afc96b230e25fa023c09d0092057c0658d19084a109c821854b0406011c77988491d26115428a8383001a131a0afc0530196012405590431a32109c212815f04d63bcc80389b902f227da135c053075d05e65b380ed8e2a374488f826a813b012404e80ed13e1027605583bf0092032c029904302be44ac2a589bd013a080c102909d138e28244a584990fc902761df817b0992401c504849916ce3dfc686870f0e22000c35b8db102f2027402640ed83a213543b68968815701240658fdf13dd012606580490156106c076867b0a96148c17883bf05520f547d18f3f0c1a080c6de849919090f5652e846f17d10aa61df873507aa0aa46de43d58932310c0b88c8485e30efc00087e116d601846de868d092612646d88e3d14e2445460740ed8cf6032c02480ec8553080c1088f3f183903b67ef8c7c8157012402983ac8093032c2a5804901da02ac26e83bf0a960bc415490e7105e080c5b583bb0c2e421c4248a428553254468c8425084e152c1548425084e0efc03083d51b7a1a24803849919fa2a5c7f38afc8157032c2a580ab09bb143c46182d99b0a152c1dd90151d02401a055c0cb009203b42a580ab07763f7c213842505b213166eb90e681573f7c0558ea11d86292a055cb21015503b6065804901da0efc68c841b05e220bc873820316d6185c4248b6c8553080c1038b6b05522fca243c56f0c2e426a1eac4c91de613140e58bf285e3152c17883d5040641445b543d5877e36f424984991c7a2f7a076c0cb1a3210942138fdf083601242a58b2107aa03b416cc203040e2dac5f882a99de6252a076c0cb0092106c7ef8b2100a607ec4a88061098a36d4348868b0992000c6e886bb0e1e401c0bc83db09260aa46618c0715ce40fc089826f01da422c32a88348553032c029841b03f63f7c4a88c331a32109c11782d910c20aa4174883087ab3f7c0558ec316ed02ae60c8ecf040e02ac75186911f86000c35d8135813a05e2024c73520860f5424380491b3e0e4c11d8d41026a0182024c73509ba421c1df804921cd13761df867921cd121e8218fdf090d13166798db4890f0f5439a8c33118a1a346d8848703a23f0451c4487918a1a2467e847b211a08ec6cf8bd288f7298c1c98a8c87ab1cd400087a503a21354024817a8197032c58541fd877e11ec1ea40cb81962ef208dc82f1245032e06580531225032e08d80cb03a2014c29181c383f61f02065c11b03a2148c4d487a700a6152c06580251f8236d4340820319fa423411d858d0a2e07f2065c0cb1469046e069811a82730efc3d7411b9352032c3d3811b090e367c1c9823b038604e484687811d81121e53e80251d463022237c1cb040e00946da41c394be423434b868b06b104e669a8a46826b1a2467e908d14bd046e06589a90f4e04d424d800102360e4c28790688237) (q (ReplayFast.packedGroup 6 0x104c6164179800a03cc6cc854b0d7e18243018dc5082605a4135815901b205e415485751fc505e630180051b323ffc68c82a9086a0f8c0bc426b828e03840eec6cb0f3903ce2a5800d000a1afc304860304d60e5400c803700b607b40ee83fd233213ac1c582cb01e60ac46c6865f1e290b2e0f686d1006e00646cc811701b63d440cf85a500260fb2158c6090a9603cc0ae8d8d0cba3c52135c26b0d7d0626158881081b7152c06d8188854b17a4152408f9b32152c74e85a502d2023a158c41d01fa27ea154c54b0c12180c74e8169080509ae2f4854b077600146cc826b054b19cc1d7426b8c120ebc68f8e7081b7036c1dd42579d3a0eea12acaef18b61a8c65d424f985e30cc1df89c2848f1fa441282e50fe508b63e285ad0f8506de1a6874c832305545c1417b957626a20bcce71075d05de73487c082cf25bc12b858e80af015c4f241558fba2254158413f8ce218b473f40f382aa054c33385d901e502ae6db80ab03fd04c61b0915706823c52079d1570b1d03661a683490b1d02ae6768e40813b27ac6518ed3189d00360068004811b03e407e8a008083010443d82ef11320b9c4504047808e3b6c635813918c9014e504800118dd011e50389d720e62802006cbb7001901061a7889710f5003674583ae800b00143bc854b001a137413580471aba00360238d19001a014c1168b190081014e023800d00a6346404682cb007a06da046cd19085e0362029c0471a32003428788c30bde152c1c98053044a344c7b182a50cbe18cc141408789aa0c1a006c053000a24fc04e800516120234043800500a600340b38047003e00146178a331f821a0c5d8854516e102360298087001a00140b38b911466009474f8bb4810f09ac0798047003e04c203bc025079a3f0434a8076801b011c3538047044a3d8c2f48d131a3202340068e790c9900368318046800b0014361800c80df01bc7cb400d808e34642a58005084a109c135801f1de60a641c14005808e19ec002800d01562cf458c8b4322ce1c3c3788e7b010e2cb2055c047001a2c641168d19027e01060558040827f003404ec053013a0eba006c67b000a0034583411b8bea0b52006c04702363b8c046813f001a06da09fc11b01e7011c079826a8237046c002805311f1046e0238d190236143c02088c301b2089468982471ec5036600680d9036d003668c803d001a0b2a08dc26b008e351c023822500a607ec002811b163904c689c817a81db03b41eb40ab8a961ac41dd409d808e021e00f90a6800b011c7ca80048083152c28790e4800b010404e80410cf62e8c0238087011a152c1dd842b082e06447718005008219ec055813f081215bc2858609170204c40bb81cb207905de1548ac68263291453881cb1bd502ae0298041075902362a583bb032208940464087800a010433d808701562e8c023867b0a9604c42738fa31fee17dc1f78ba50e2e408a098c67b14622e94248825317d102ae0558ba2810f19ec02080050eaa011c1128d130992021c6438a6d026232242978c450e460de2098c1d110ee04748318ad8810f010400280470cf639e404340ab94622e9c1278ba4810f28c45c782531749001633d804100a6243c02380051a320104029854b0d5e0eb2002c67b00822e8c05581cb0cf6011c0208c27027e021c5c08f3d0012008c0348b8f01d644d4341869f0d6e0012055c67b008e01046138bf6810f0104029867b121e021c023804100a619ec0bc8d1902622e046138b6f039602aa098cd190a961aba055cb8503f6356c6a387b9088202ac7fb87bb07c6433421a85e90779021e0208053074d01060bb8087008204c40298ee3036e07ec12a42a9981e03dc2b34177808e3464043854b02ee09e640b83f282ef014c0438d191dc600f416583ae810f014c098808702ee06dc0fd804104ab248c48c81cd0f8106de68c854b036d05de0438131008e03640bb826a81b3346421884330a96143c872840901b215ba0b4c76f20da0b5206cc60902d23a72043c047010e036400f817b807a34643838949053e0e2206ccd19007a0b2c1354087808e014c0bd800d9a3210c4219854b1b3e143c20482551ea215bc46182d501b2021c68c80d90a9615b4304800c8083011c02082d901e7007c36f408d8e020a92020c053008e04c4079827905b2007c2a58d1907e613bc1c981fb008202342f785e912de163c12b829b067a176c33584b10d421fd41548c0e85b309e407981311a32152c13581b79b3e143c16581b709d50106020838d09d509e602981311a3203cc01e82790597143c461838f0bde120a152c5711af6443213cc1fb0f8245a40e88b78842f03f47c54193854a10440c940f3808e014c68c8433086203cc204817b82ee0eba079c047026205dc079854b1a3210bc029856f1ea2080c0bc81691d3a18242de85bf21fe07ec0bd827910d6027c432417b82f6135410b81cb059640f454342cb81fa39ec8658a58842f304c07e8be682ef152c68c8431003e134410b40f38a963464218843300a603cc2b88409075d03ce68c842f0262014c101817902ee132407986a502f61f0413cd16903a22fca0bdc17b03a205ec8b48279124905de0bc80470a963464217813100a615bc0b48e9d0c1216fc87f81fb020605da154c1cb0f7909e65268253183105a628a84c702d213aa006ce9d0a2a) (ReplayFast.packedGroup 6 0x42e4148418b99c2335c8398c7082ff00dc0bf80050cca06266bf8188830f09ec7bd884a82ff00dc0028d7f043e052c095cd8b12be35ba072d03302fe0c2c072812b054d05fe8aa832282f3328424b8ca882971a8425890b681e7126c24c8c5c806f00dc27481cf0ade03cc7988e7081e703cc0ce803722be03cc6078f59187613a40e7856f0a9e0ee4731800504b608ac10185130736052c416824707de05e43ed818d0482433483c417994163f0c638414b877201440f7818702aa453416a81070256188c6b2815281e7001401b84e9039e15bc6f183b901e6091c41088230c86191440f85b91015024e0038b8080a31f043f882670fb500de0e7803702223b5a01bc1cf006e13cc73883f7195e3afc2b74037806e0e9201fc3b9012500de01f8179032a00140e7824f075e353401b801921d20dc4151817f00b6052c0a8805108d629d4468838e82ff062c0bf856f002a146c8ad424f9a9a00142bb910d0ae6138469c854f048e17041c78037075d091e230814f08d106561d2821f02f20ebc062c35f006e03146e7417982f2067401f81791876073c00283af032a080c0f3cbbb150646a44fb4195806e15dc2b984f1032a01047748539071e318424f419d975a001c5dd417984ae0e940028179075d06562a784f30ea645320c7ce3321d106363f3882105d61f7a0c4c4b10585060608d83ba82f334dc6a28d75003200dc0ce81b50baa17741c7859d0f05059612087da81b718f431b829b0b32175a05cd08b1ce1011e0468046807f08a401f857709e60e9201fd095045215dc278910d000a02e4828811315ba1b7475f854f08ce0f94845816f04b6036c1b2835d029230b401f82db1dd20caa06dc32d0fea06341238c0e817308a42bb84f109c200140bc8ebf0172096c0c0836506ba00fc0b280da830302e400281791bc608a42bb84f11d7e138427985d50d4212c43fa83af181e00dc165816599d21e8c67540b982f2153c114857709e23afc27084f3000a0d9c0c080b902ca377c0ca82891ef6098401f838f07d238320bcc2290ae5036e002914f045215dc27882c1221a091c60781790292053c3cc847501c6039415a80da83030d9c2bb84c90536175c0c0827b20ce062419287f5059e093a0c0c29b05460d9c1a18d6d06521fd4082824e817306040f38ce914b6063c05c897c8587202c40f86491045030e08180c2855334dc154420d8aae08320d3c4cf034d0ac62d585cc852f0dbc42f41fd967e12fa0f6cd5900650646755819083433aac3b081ef0331061607f872a82cf167c6bb416398f2323c0b18c8a800b19ec0028ba0827f00646ba8d6f1dce0b1c02d41319dce43a2065c9c118563a1460e400d801a2e02063c7d30b521f52006cdf516dd0016002800d018e143c46185e50a9636142748d990196128431781a10a7a3aac2d98ee70f3e1692065c54b0a1e361446184e91b3e36647b0857b0cb6197c8bb813f03de0684206897c818f00342a5800509d215ba006c005001a36642a58e930776024e2138425205615ba019c66302cd0036002803301260032019c033000a152c15883ba8067003401980c7000a2edc8cc835d0452152c14b8572818f00140068229108e12c4002800d045200cc2a585730c0e031c0c08130818f00342a58005045215cc303884700661a8427880c70bae46645db90311b32032c264839503da42dc68c81310c4a35c420b8185064603ac16181fc83db0b2c60740c79a6e07b41448365018e0b22062c0c500a240bc67d42cb84520b0e455888504d221b2019c00d0066152c00282290ae10ac62158b10855335d46a2819883fb0aa45f5900d03fa2fc2154cedb1f1626ea03dc35500f642dc32a8826852f435c0b3429193ae31943d78c6a84ef312424b8c4a84d70a5c82b8988848f1f0412387d0849f011c221829712f63b4c4c4424784ca1f6a0bcc1791015077640f88230c8620820cbc8c1117e191c455418986ce0c941a385f102c905e64118645104105961b386e6801b00146aa800c81572af45e486a3172d0036006800509e236640b280ab000905de17a8be682cb032c08b4131806e006400a86d31a3102763f887e705ca2082023c047013903ce3f88fcd1041036e0058196815713c46cc80cb03b9023e04780ab05f20bb43f140ab8f920b8c3e5408f8f261e3417087948067001427983ae801b02ac01b80050032023c2a5800d01ae036c36882910aee16640c3803302d2016c0bb814d02963324433826b048e193c41040db803207b415c805a8067035c0c380f2801b152c2b88005015600dc047800d02ca07b4098803301b6045a098c13104ed00ce0ee800502fe07b400c854b006644a40bc80d91ef2420a0b2c203000a02ac00c8037011e003402d819d02ca34fc67d8177018e062466481310f3a0a9418686350d4220ec12742a58fe2207c325882284d730ec12bc821103e19443f8408d811a30ea0bcc1690be20b444b782a681e705dc0c4879c8157023c00282a50d7d023e07980ab00b202ac002801901e60314047836d00a244ea047c0f3000a05e408b814d028209ac3048603011d05e60028d990d7e0aa40ee40ab81e600342a5817905861fac0554179801a03cc2a58179028a0d843ad86bf0cbe059a0bcc00501e6152c6cc8179022e05340a0826b0c12095a135cf390ce219b406b86310c5a))) (q (q (ReplayFast.packedGroup 6 0x3ce3208013142e011c32080131316126443785a7077e126481440d7877e12640028b5901ae03be528885b12e9035e00280b993ea12643cd8c0c814b03cc0028641002640841ec870f0d162c1402383591345011e0238f471daa08940758103014a2e445d9800501720f2c5d88419092e112205ccca102f229dc2228ae0814b011c3208005044a1b7476a81030d4e3d1c00980b901ae0294073c0ab1865039666986a315f502963208005044a1b7476a80eb1e8e1264052849901ca1d4454440e5877e08947d280e312ba106422440e3877e009424740d7972e43445ce40b981d619045c180d7037603ac24c80e30c4e2304444814f116202e417d88d281c71d445b040d796622ccc59b84191dd9011e4d48047175d03160028c96813f0a1c46286b902f9011e04f852300022e5c002804701ae190400984992042316431380e3018a0f4c52940c589323504437409f800a011c06b86410026027c1d780c518662c3c10884c4818b035c24c80e502d6031462080e71529039624c80d7018a289c880886e813f2e5c04f80d7093203940628a69184a039e108886e81cb2cdc062c6270189027e04f893714c6319c8438b3281af190430b90f50226088c1b3910f1bc63aac3fa409f877e126404f80d70c4e03941e9892d14a6421c61140e5877e1264071cb2514360f5c7f8886f0e2a0c0c17c8df681af24e45348b37210e31b204fc6410c2e43d487c822306ce378c2d785b50fe9011e02389a7008e324c023809f185e03bc64840c5818a208a023c047000a035c07140b991120a0c05c88b081c703144f790d113e9035e02386410026001404f80c501ae30cc66083c11792126c20740d7a1a232e45ac80d717050316320914f0c6e35fc83a8e1d0b32095c6d38280813f011c3208b87013d02e617982b71139011e5d780470a46190400980050172031400088df135a16244d540d784222d8a062c0c5078200044cc89971cbe3dfc43f90c6818b00044cd40b9800e1904009800501e6408405c80c507b21c3c38a870d0e4a1cb467e870501ae26fc4e788db12d627442fe8419004a189c84284470cae19647f084770242047c1ef82ad04861c8206bc3d90e1e1a2c6a08060818b31a46128c6313aa17f407f85e08173268c002864101e640841118ff101d621e40798641173a2e5c052c62700af12c446040478c82004c04f8047069e015c32080050172029406b864116aa0f6c38787150e221a2c378872d1b6203140f0898f11aa266c4cc89971f8242e431385fd0a56195a062c06100be0de410184c90aee17dc32c80c501fe2d743138b60818b30cc3138b2a814b190405c902101ca0f64387872501c63fc407340478c82027c009804700af30bc02b80a5018a2442077c0ff0bfa2d1a052cc49139609dc62585fd0832061202bc05716aa08444f240478c82001402380a504ad035e0778d0707b21c3c3788e6101ae2382077d1370001039632080b920420f6438787110d161c946d880e301ce2314072892d1f82294a073c1e113a6421c46d40e581de23140e8892c81c72c945998b3102ea2642023c0050c82036c00980b9008e190483b40478c82011a062cb091d4228ca04fc09f018a0d9c0028d7f0295035e5aa800103c2280c12989fa818b0d9c111809f000a04aa05cc95901e6126424d8a8516ba3a84668409f800a027c8a78d4b03b9027e12b800501b61a84023408d84ae453c0ee40478962065a009cd55002500de73888d90bce3962009c013008e00dc0e7861702f6079a023c037018a011c04680051afe02e46be82c308b211743ce87df013e1ff2062c037008e023400281888173001401b8d7f008e023415240a59afe0a92046c08d014a07c43b08eab026102966c5813e811b0064274856d058a35bc6ba818e80a315342904047978e00dc0e78617000a35fc0238d7d035641ec05c4047808e023401b81cf0c2e004c002825b1afe0a9406b80a500a207bc3b040a5806e004c2b584e9039e185c5f38161063a02946af883a808f02342748037039e185c0028d7f008e35f40d581a101730b0c22e8ead1705023601b81cf0c2e1814009800504b635fc1d7802109e639c405c83f708be11641618c0f1e2215ac0468d7d1a9a353c53a844c811b01440ae8aab1aad011e0d082a4802700dc00990411afa3d02009c21f0026014c023821f205a0ebc029c21f09e612cc7384047818a0eba009c21f000a00dc6bf80471ce202e446c85e71cb20d9c0a58bbb000a00dc6bf80471ce202e425884f3043e23642f3854d1cb20d9c816814b13ce3d4402981db19d2004c72c80070b7a17dc046831f01ca1a84135884e811b0c8c7ba80eb02c63be41c7401393ce0d9c01083110616067c009808d01c6055c16d82a3019102361a282db2066296a029c21f000a061c664404781ce05fc10f803700a6011c062808d1775031606283a4811b014c1b5821f000a35fc04681bf04ea06343ed882307823d6c2be870d0d662f4420c8bd8811b06642df90c280a7087c002902d02562eec0298047011a06640b38186811b06fc046818d1eb61c3c345805f1369011e264804681cf05fc10f8367205a00dc002812b1776014c0c580e7037e06347ad8711123e36c47e08a9112ee04e4545418d953240f44b240e79ea2181c0cc8ea906160c7c073826b0f15062e264818b0782) (ReplayFast.packedGroup 6 0x24548638025203e40f42648f65179e06fc1338ba302962f4411d850f0a7a07942c88661115505fe48a817f20262a1a0bfc775179505f6003817d07362e8a0bec3bf02f7404c5e54179a2ea2eba0bad147175d05ae7c782bf1cf502360468e2e827b04f43ad4167800e32020b1c03d1f4e45fc8ad8e0c82c30c6c070413397861e9c1ca8baf0266057e0038ba082670e4c09981fb0f8205468b48919039a23e2099c1331aba04cc5d78bbf02960efc1ec870f1b561c941138b83177a45b433f8efc829712545de4133977e04cc5d7413f800e2762099c9a902630efc084412b9de21052079c4ad0c22390a058c4ad02260da430880b102ba19c416380c881e30fd42af8e7a81b72cfc8b740b99ad21e1a05ac3ef1fba30da04cc00718f900ae107854104820f3c0fc89fd1a1e1d8c3b388b9055616040d4901900560ce4737408d8d3a18e2023c6210986329a01bc641011a00146bf90d1000e1904016808d017202d404c8037077e1264002804708b239c41c98b4113b6216c5fd40b5816a15b46a340b5803e0e0c22c84b0813302e40028641011a35fc016815f0c26117422c85d51ce20262046c02d011a3e8c32084e7006e02e42588f311ce23fdc56e81130f510236002864101b6023202bc4ef0add00de02b8499005a190400280370c4e02d427380f1118203cc0af861308ba116442c81d91ce2357c14a8b83114e0ba444e40f3800a190401680f122be3e8c1dc84b101e63e8c1dc88d320ba3cc444e824711620bdc5c140b5806e189c05a40db805a1904002908b1a6e462c2ee85d510ae3fb414f829d0b3a00241d684110a360e3a05ac641000a02d46bf8822816b001432080b51046453c12b40b581b6208a01bc02d1cf20efc24c8005000e00dc29180b5040636f41c989da806f00dc101802d1cf20efc24c80051b7a27d201bc02d1cf2015c24c8641000a1b7409580370c26014c098845d0baa02663ce82a502a241f43c480990fbd04c673c8130806f0014016849900ae39e4320812b006e12c4098cdf3110904ae2bb84f31be61f42080d10b1b8d03ce3fa8f31048d03c66f18d7f1f4502d6003802d1cf2015c1df8499000a02e40af80f109ce15dc22c8e71072602d46de89da81e3001466340ef9bc618dc2f783ba81c700f431383bf09321c3406b90270e0a08ec27f877308fa0e3a05cc499101500b60168bbe80ff442411190fa805b00b43208005017218f483a807f02661dcc1d340d7807a12641e586270e2a1c34813875d0e0a13fc63a838f076a178a062c007171d02e686880a480af02943138641000a015a03fc63d20ea04cc03f40579f3241d44114047814a12643138641000a12c407988c1069e35fc6d78866805b00b45d9802d008e02e402b80ef0c4e36ec32080051f2a30bc1ab80c520ea097c45840c59122453c44540b9805a28cc016805701de02e44d382410796189c6f082071d9e427c76686910d1207240e08dd10eba33f4136877b0b0622e41a984b70a12047c73740b98c82004c5844057818a00b60168a3900ae0014023802d19820904037c25b0fb5015e0238c07005b015c320801309320efc052802d13423e5405c806f145a0d5c1ec87151ba2285c102826f0396238a037cf95134204441df84990482035c1ec87150e1a374467e88b91d96046407183571bd209b4476820300dd038e4d0890a81af3fd471740b9808e28ac02386410026015c01680b91342126458080e3121102e60238b6c805b029402b8641002602e40168f950c4e0efc24c83d90e2a1cb4516904d146d00b631383bf093209040038f9501ae0f6438787150e1a1c943788dd10eba1cb467e87050ef6160c45c8e2f1a1e3b2c25b83b50242047c016847701e244ac6f485090e8a1d1c38f812b12623edc56840f181e241345538fb7120103c647e8fb7153d035e1208627077e035c6f482411842224c8118acd0e1a3edc67e8e2f1259035e24c8b31164a408c384904c8173011c51580470c82004c02b80a516020efc24c800501720f6438687050e52038c4848fb7155d02e61df849917de408c3868cfd0e0a1ca45628fb71242009411c40a5800a2f1202bc0a513de011c320801300ae02940028cc116ee28e41e08641000a090458782071d9e216c3488dd10fae09b441586530c2e096c44740a580ae19040098047000a12641df80b901ae03bc07880a481e723048a788aa81e312641df885b086e090400380f10f4a37a41ec87150e1a1d7467e877b18ea38bc6878ecb096e235c01685090e7e1ab408080f3138e0e6c4e040f38226096c41f40f189320efc42d89a281df011c5b940d7800a011c320801300ae02e458e8995142e0efc24c83d90e2a1d74387868b0482018463a82030a7e41442b88d311b0102e61df8499162a02e407740578c82004c023800500ae035c1e08b0f01e2292c4b88a850936216a078cb77135a03c45e440d798362d945028cd301e22a3a02bc499077e011c07980571456029642d896880af03cc052816b008e190400980d70c4e0efc24c805704821e6c00383d90e1e1c5438687250de237443ae8cfd0e0a1dec63a88b91a1e12dc1da8121023e00b423b85090e8a1d1c38f89ab0257001c1ef844706f617dc26486d70aee080c155405781e6011c320801301ae189c24c8005133e0efc7f8886f01d6080c5b5887900ad)) (q (ReplayFast.packedGroup 6 0x1904033402b80561e1a098c0192252016a079c3bf1981036e4d089a8815f02bc20940c587ea1f62050c241136501be26b8fd480571a440158688807f2dcc01f839500dd00fe0508005007e00b4764825b146a05945e2406f80de2fdc0038bfd00df02845d7806f1d9200fc01b8ec9013101be0378139175d01be050800500e22ebc0038c830482001403740a18eae03145cd803f0142036c7e980c5175e29fc0b3839b01e50316050803f018a036e4d086412096187c1808820818b2ebc06d80c5073613e40fe881481b705f406d40a196e602845e140f396ae1e9466240a1972626a40c38bae812740246ff407981f617e470191930d1e0ed43bf403f975e04c401f8ec901262a0c0498c5b007e2ebc03c80931342303c76480f3000a096c05040f3934203cc099904b199a0e6c06d41339976187c66688b71041024e03c89a1007e3b247db8093026504e60038a6a812701e40498005007e3b2412d89a102721b343ed413984b62dcc050c3fd01421f6c1208bce8127024c03c89a1007e3b247db813394be28dc50986a301460da452a409381260e6c5c98baf00f20f0c4d083fd01621ff40bd8ad281630ff4050c3f50ff9024e5d7807913420f0c0038c43000e0f5c38786f11cf631ea03ccbc7175e024c1ca80790161024e03c8baf0142001401f89b901261e5c5b64093981a3d6c387868b0de2368c1bb8f8317dd01e603c8395175e001c4ec8baf014200140038079007e04e47ad870f0d163e0c030805f0406082c82b848b012630aa03cc9a9007e02845d787a7073600147648079145e129c7e4870f0d163c74101805f01d6449c099860f06d20cb482f867080f33b2403c8a8107823a648638203041613247fe8a5480f3129c1e1815904823d6c74c90c700f21c3c10184c902321a2c7a8857700be123432f914482b30f0c8d490c70406082c26485770c1e30e2050cb73175e04c45d7803f02f205644f98c571d9229fc66683c3014232da0acc03f175e05644e68ec912da0f0c09f9013073627c20bccbc3007e2ebc7648159139a25b41e18cee82b300fc5d78187041e3b248d48a5e81570d941ae82a681270da4253812d020a056201fc03f1f6e385c4d08baf01260e545de83fd17262efc55c83f5092a111445990251469024e0338005175e00fc05583a1002e26840248d551c2e043c36d8139012605e45d04189883e2af20bccb0b17820a1c280889a81572ebc01f8e17021e03ac4d08fb7015605d60038c7a815702ac6198495156246045bf40ab81562e4a0a5c41f08322b6a055c0ab027b12543a14139800e320a01fc757007d04c600388448197001c5d340499cae14648708382807f26a40338baf007e01246078bed019612b4306884d01d6044c0988b6b0406398c58040cb980e256c6024049975e00fc1cd800718862ebc0338005007e0e6c1e28049000e0e6c0ab8c848093001c8cd8007073632141df8007000a05d474c90c70406082c1cd84c91ffa032a01fcb7300ce04e401f8baf000a052c810813d00922e5a09ec007188e20bc09e8b388093001c256860d2176310c56a875b084201220a5cbaf00ce00fc03880050086052c1e283c1077e04f466c8ec303e5052e033803f02722ebc0ab80f321ce04f41038b16827300fc5d78067000a04e45f68c071b460ddc3798711180a303424a9016827300140e783fd027240843fe8f8708861e747f881170c1e10fc4104139830a0e947b7813d047604e45a88de1196900fe0338baf02f200fc60784ad17da00140c583bf1c7900fe5d78179007e2e4c5df8067077e148c00380050312004c5418ccf16b609041038ecf10b6427c3488689039207046e8875d19fa09b445c832f08da11cc08f814a831312b4306884d217603ac089805f0d1206345098a5521de082c29f8188831b017c34487651571062673e8e810b9100fe5d781791726019c01f8188831738f41e184b4831329ec66183c302ad00fe03383bf007e03ac4c9403f800a00fc0ab8cc921aa004c5ad4157895a38f201fcccf02ae183401f8ec482f305e45df41859d0a32ca0bec0070e3905e65d78139177905d64ad8cb882af2a0466387a516b1052e36b86b30b0a1d1c2a3413381f603e461041318c1a36543b48d28816b0c9c19482290525019e0338b728163001c5fb402b9ba21d7467e802a80cf05e40338bc28143439c10580b51efd019e5d7814b177e02c405081310112290400e80070222019c10183bf011212b40998f7f07de118c2358f4d0c1628c40de8942826702247b48a3a826302245d780a11ece285a050c0a1178d03ce0038bac8143052c0588bbf175e03cc088817520920efc09981310142057c0ab8913203e0f5c18c8ac082af12b41df83d70e1a33f4489903d019e00948638c8d037e03047b284c9023208ec0f2815682632efc5d783bf049103ce0a589a1016302c45d78bbf011204c44b640b1975e2efc1df80b1021226d2058c0f3029602c40c240f3975e052c0998bbf030a03cc4fb8007041e42440d6839b199103ce7ee80f30b6e05f47ee4187800e42440c38ba082fb05f4200418787362f020c2c6ed1c1d05fe2a08d508143044425684290e6242ec30580a11c3105f6212885c829704cc0a58c57029632dc5df9171192a052e0a5817982662e4a0a5c17901122ebc5df83bf02fa05fc53c8007077e) (ReplayFast.packedGroup 6 0x39e879856b1d2a0eec286845712c614f2072c3d1000a026206bc18701a20f440028373005a02644da40d188460f440028fff189a177c25190dd0276365c230824d1dca0972061c0d71eb5028e08f8bc2812328d4048807f1e8e028c048807f006e2a4c110821d06e604440cc80c306f22e0c06884d701ca32fa068cb5301a22a92072c0d115d5028e01b807f01460242071cd2116b1028e7a38fa102224524251806d1b820fbc10185f706ee1bdc3788dc90146038c51f91411479038e0888dc122921fe4086833a81470f0c571406f83a2084c143806e812300dc4d480010a46061a03fc03701fe01fc04880e302e244e405180070296059c76a80eb174a12547c540a381fe01fc1e8910906d60a7c01e9107006e0dcc05180911785038e0038ba322120dac14f803d220e0dcc1e88bcd0147089484983ae812301fc01b809107a2410c74d8fb8812303fc03f8037227205c404880e520960d9c8b880e301462bea072c03701fe01fc0b880912272039472a80eb027a0dcc07340e5806e03fc03f8171012244e401b80e502d62e0a072cc3301ca038e7418d251551024688290132272001c0bd8e551792062c57a8ad91eb6038c8128af701222bca0c5c42103be2f3a0bdcbcf1a4a15047ad8aa711022d720b8c37307a245ea03fca35177a05c407f8037031601fc0ca83d1000a063c585407f82f20f44002817b01461a8c03f418b806e03fc0c38025031608740ce418b83162c2a0cec1eb04fa08ec7b2419987861bcc37887110b9e2b8a0b8cbbd006e05c47d98a80832f3f6c53f4171806e03fc0b88bbc831f094c5ea417182e22f0c112818e82e305c40c58b59032b08740c7c7231cf5062e1e18fc682e30f0c7ad81df1efe431c38784391b56069c8a040ff87a200dc07f89a9000a2a8a07fc0ff023e00dc4d48bbd02e2061c5e2800717420f041b983d11ffe442401690fb040636f4249849501222f620b8c1711779061e1b9818387a20eba0b8c00719023ffc8a581710e1e1a2c7be8aea82e3408c65f40ff978a0f0408f8037135200047ad90d52172132c269870f21ce3dfc345805f02e203fc1f8843b0d6a152410c85970d8105c67ad870f0d16017c1e08f7f14f2026c067411f9b7e00da086cf5f0aa204448a484a31b823bfc3fc840b1e7502ee0e88b1c806f2dcc01b891280eb0a542e1853c806f00dc03a8b931aba2ef201bc03701760f448218e9b075902ee5c9803702be047c05d8a34817f0efc53d40bb8af20f0c7df8fc9019e40f438682af038e33f47278c8c813312b4048c36f007a3ffc88491070ba61cea01bc037172501fe1b38c36806f01d40c3807f02ea04fc1e8809101760eb4003817118fa001c1e88037190902460038c8307a20eb404c84ed03d620dc04880be81330854003809917120184345870f1902150480b8493193e0d4456b40bb827611c419040918852041c8b1812920660434209901b1af2054a03fc18700ea2ef405d83931ffe26a4048807e82b30fe41fb8f311d660eec26f82988123014c01e910922961d6c14f8183023202440ca80bf1be6439c1d883bf1b3a2bea05fc3c1017d01fe0cb803d2212063c7b7875b053e0dac0c5838f21ce161c7bd83bb0b3e056403f41978782337203fc20310fa044c441845100fd0656111861702260d6a048c03d07ee02441bf801481772ef42ab839313523ffc0c78fff0aae44243ad829f0316065c05d919f0329065e1258600832b33641d98b64831f008401e91091ede1d6c14f818b071e06d42c380150a220eea0c5c4851e2d061e51a89a9178a009474c903d1eca080c789412f87a2280c01b8a08817f3f6482b805e813b1fac712407b807a3dbc3ad90a5025e3e9c8bf829d071e14e4022407596e6244c5c9843700ea057c0c5807b1a8e007c1008e7904423dbc3ad8069072609cc05f8123011f02745c1407b972601d40c5815f00f6023a09cc5f3027101ee0af807b031501fe19182b902b901ee7ff84370af2452c7b7807f0eb6046403d8187177d01fe01e818e80f715e47ff910922961d6c08c829f0782101429c841107c201ec03f8cbf15d61254397407f886e3ffc884803d053a0a7c1e8807f1ce2361c00a838115e21a84814407b9ffe15e401e910722120a7c20885a10c7e0f842d1859d0eb6121429c84371ede0a741b383d113e601fc73883bb1ef6361c29f801507022bc435084b10baa2024406880700f6397c2928cda831f0e3c1c98f7b0b0e17b20c3d0230e2a1c343ae87050c0210140c3418185aa17cc0c04183853e0a746c3408fa29600f488382d322120dac21b86cb022e2e0c3ca8793053e023c16f82e50f220e1c3d0828b0306087c3818620831728d40c7831502be063c0c58d4704063d6c3878dab1d5d062e6a38e79043a0e4c0c5418f856626a20c6c8cf1b11062e5ed9087162501d65e280752086057a0c3c3bf092a11e2091c5e9057a13dc7fb4075972601d451a412187a230ec01b8c32823f0e4c5e04075830e01d45e0839302bd01d601283c31f923efc091870d207a33f40e381d700ea048408f905a824700941e18fc91f7e1c3c38680cf207a1a2c67e81c71efa01d419b80a70245061e4d48d5b01d6351c10e8a350a0e2e841c98bc1210e2c2a0bdc00515d505e6081812d1f3a37ba0b2c1031f3d05668a5906f1edd04e62fa83ba8267)))) (q (q (ReplayFast.packedGroup 6 0x1b2033c003175d013603383730aae27b40478a491826368c06a804d2089023e1b9808e8143000c648406793520dcc033409180062ff2047cfa50755013637e84d50099019e4d083aa809b1bc41bd40378006277a016c39f1729004e48a852d1619001e00189a113bd000e1e88003007e000c05b8a3507a2001c0028bc5011e004c7428013000e0f44001803f009a087c0f48f2d0786019c81440138026001c1e88003007e013410f81e91e5a00146828019078601c41548001218e13240cd81b5103a0c5a009c02d07a201c40038003007e013410f81e91e5a004a016c02d006e3142047c007009a35544d4404d81222c2c026800302fa023a048c0a5000d023e86a8bc0806f108c25180910099001e5e18003006e0e6c02683d1000e000c7e9808f14d500de0508037009a424400183d11fa6023c53e40a1806e013400183d11fa6023c0398a46811f000c0af804d07360bf203dc11d1cc900de01b83d1007e000a01bc9a90402000c4d48017009a40d401b8b8322d62c2a01bc00300f60e6c01b817480f7013401b8bbd005a13e459f806b87fa0fd43fd4067805a374a026c02d172500de06d8002805b001c5d083950007244c0018037000e01340168067207628c2033c04d00f500b60268003006e00b403d81d500ce083c6998db50476008c041404d809a01ac0018037014200b4033820f21ce40ec05f404d800600dc03580a103aa00b4033820f0f0e1b84873903b01721a341a783b1092636c402680c102b6057408c812d01d63524509406b8142000c01b802d00ce083c2e540679352057c0018037014240ec51a806b1aba3ffc0018037005a098c2ab83d1011e1224033407b80f6032a050c07b1781022627e83ff0aaa0f8c1dd407b8112057a016c15f12262f0c0168d5507a2001403d8003006e2f1451a87ff161500b60358393000600dc03d83d1000a00b481e8a34805b098c12d87db03aa099451d802d0141023e6ad9025101501fe1318125046645a433b407b978601ac7ff807f000600dc13183d1000a007c03d407f9ffe01ac1e88005000600dc131807f0042058a03fcfff00d6022404783d1000a000c01b807f014e03cc05140a784c644142d390e713fd01fe0018037078201fc051c159000600dc13181fb22d200f4051838f0a72458c041853907a2001478084110b3a1684212906f0776029c1c080b5092612b406685d5109604ba05ac461207e18342b58295024221a443182e710c9029e2e3838281470f44001803704c63dbc00285871ef634ec0dc859b0ae20964890822f05360cf430b8113016901fe13185a700fd023e7ff80d3177d02261c9806a80ff0f0487389aa80d7000c5c9402da35200b202ac26322d2070a016ce991501007610286c68007244c016807f000601ac051808907860f5c3868cfd207a1c3c6d581cb21960ddc1f78bc31616007402a8bbf1fce2ae202ac05521810226016807f13520f0c05e90e680d700b403f90cb06ee0fbc1bc903b004a0f0c003806b06e602240848f65099a40f406783d7047a08fc0e9870d19fa323405380a3229204fc4fa8183011e39bc28240a380fe432c73d8bbc8113000c00380891901023e287881a811300b403f903b00063314001806b005a01fc66590cb06ee0de42d8903b0a1e40f40e581c51d2e206a03fc02d00060f441318e4a80d7244c03f83c100060f440168f5b04c61c3c0448f7f1b560fbc05180e300d6042c88e806d0bee080c8a0406b80fe0f4401682630006022405180e30a820f047bf83ef1eb61c3c6d5870d203e034400e8115232e01ac10185630bee283c7778a39084611841dd814f229a023a068c3d1005a098c0018089203e065a051c3d104c6022480f8a7e80ff000c03f80a301a2237c21b83c101ae039c10785410f0e21546ec86910d121d7467e8763034622e2073c0031235035e00183d104c63e4a068d01f07a2098c044896d203e0f4413180890782042451e40a3800601fc05188df000601fc05183c100060912051d01f1eb61c3c34583c11efe0f44131808912da1e1c56940039226057c05280d7014600b41e0901f218e13240688003138a25a2001c0e71aaa0344016901f03623d6c3888db10e1e1adc1e08f7f203e285c0e59135009a000c09a40e781a200b480f80e681a300b406b80d11aaa03b41018a9281db0f0458581cb01d9039e051896881c70f0480f8f7f07ea28da06bc0a51f662ef2068c0a31351030e1fa89ec81470294051802d1eb63a6438782030416247430b8b82817b0f0c7e4903d0e1a09943a440a3814602961e880a481470f44016837307823d6c74c90c71efe1c3c103868b00be028c29183ae814702f45de40999d0a32e2048cd2f03c501fe489802d96e600dc03f8091005a34547a380991bfa3dbc11d8fa11c0e410c1008a930406028c5f18ccb01c61bcc3888b6717ad028e06880a301862af2068c0d1018630cc65f83c10c5245842a0874b21da2d4a068cc3b17c218a458b40a395fe30ec3148aac8133410c1b983d101320eba016c09100fe00dc05180d107a2001406b83c501ce001c0ab83d106e600b45d640e787a203441b980d7075200b44da860d052e174c73640e5849a3dc206bc0d101ae061c1e8800506e600b407280ff221243ec0fa82031f8601846de83ef0d1a124c3798eb101cd03fe1e083bf19c1) (q (ReplayFast.packedGroup 6 0x36c437f8f831a3643ac59d805318f5017e3bb8dc30d2e1a2c378805e813f2f046738b7280df1b3c33e8b92807f00fc0338d83122501660028bc4809b101c6fc403f9226030c026803f0746016401f802b00de302c04f839917ed027e08f8d2c80df00fc03783991a223202015ccc500563022037c4cf03f101665b9805904820dcc1fe800100e2096c0628bbc80b300fc1b980a709560e8c02c82850166415c0378bf718fa369456b406fa0ae00bc0378c09180e2b246fc86a91d7501be67f876680b312ac1b980010c2e434c0899097207e04f482b908b01de0bfc5e3404d818601cc06681bf03ee07a402c80db017a013404f80e702de016406681f7017a07a402684d51da6028202cc0cd03d207dc1cc8059108601bc55186c906e600040688d93019e080c257836f0d261fdc33740d198f62b0c5a840cf86e600046c98e7b04061bbc36e86fb208a0dcc1fe8c8518f631f41fa8e2c819b019c1b9800107462a8c421811100de03345b48b82819b03e44a08f55209d01be1b9800115460444364884302de01bc5c1905712823d5409a409f89aa084404f40c386e602fe0008bc4817300f47ff8f6f0eb61d3c242919c813700140008e8b1785025e2ab83011b3632ea002c005016a019c5de86c91c220f745df8bc7092601e620c85f9169900162ab8001000a019c4d4801f19be01a47088d5d04620e7409181630d920e7c0ac83dd0e9a053c3fa8bc6806f0e74000400580020084033839d13520e7c66f82011c22351c1018b731782244c5c18bc703aa3c843428fc080032e4c01b817b012e00dc05c80bf030a33dc7428001004a152c0028c0515ca0eec03c8ea318f62d441cb812f196a080c0ea8e671c6a026c74640018a9601c4742800115ca3a845a883bb043e04ba05fc0cd006d01e62a58eb700f21a24377805f9772017a05cc037000a01c436783fd017200142a580be8173030c3fe40798a9601e204bc037000a1b2401b80b9019a025c01b80050a960e641d18e1102e2344c1018d930ed631ea066c6cf000902e601b80050a9601c436780b9017f002c70883bb01e6042c29987cc817300142a588df13de030c4f68399074638444fb8bab02e239da01bc037172502c60ea8c3d1d1a0fbc7a79056806f2f0c01b80918d92019a01bc037016a02c465940799d6e0cca01bc037016a2ef41fa84191c220f742498127201500de01b80b500e6024406980cf07ea083c099807901a102462ac80a0806f02fc05a803704c604cc05083f51cf61bd46918801017100de05a80a1012200dc066811d1c4d00de050816b01ce059401b40ad8f0e1a346d886890df633f410780251d9a1c647f5823f047a02b41078e891d4e34ac7e1913f03a61572093c5f9178d036624983dc8067152c2738028801700147ca86cf1c221b242a585e9034a35ec0b4813f1a2638540818fb7044a002c01980e102a603640ba40f3800a152c1dd86c91c22042c7ca86cf01e635547b1856f044a3af425d853109f639ac31d86750b3a07b40b483990326385408186a50016038406c8147024e31da019c71b006505f61878d711e2905ee364800482eb36b478a41738a9614cc29b88c31b0a196c2b741539ec205cc151829b0192054a0b8c54b00532d7c014874c82cf1d343fa4163a11634dc7fb415fa29a2e141dd415d87921acc29f8eb682b716742ad4159919e2b7a09ec60d0952119c09e8f3882af152c1dd842304f1015e1f180568297152c1dd845301e504fe7b583ba827b119c2358fcb07c6100202bd00100ae0ffa023c5e9008d04ee8708ef6826b01843448b03161e3fe454d412f886210cc3d5412d9d7a0a542e28ff6822b090408a41219f4a028a088c071043e07a4862902d04fa0dac1af81e9043e00640888eb8823f00bc7824115a2d21ed2088c1b304c1043612085410ec6158c155826d1eda1ba4198405580860152023c021008d03b61ab80ec82170ee48724109853a442a083c431200503fe385800481e70f7400240ed81fa0c12052c0a516f5038e2f4861881af422c69b883681970f3c4a29036814f0e6401f406f820e10a425588bb1e9e42c430984010b4639cc27d85ea80830e8c033402d96ae23fc59787751639004e30d80078fea010461d4003977a004c00389a90d9e00b408880a700063d1c76b80ed0121000e05381111aba2a4c8cb820301da032c071806f01ae000c89240cb8222465c6ae8fa101ce032c026862901b503b63ff804c816742ec7a7861308020f94059400380063682073c003185d038e0018c0281b7000c64a40d780062faa06ac0031939034e0018c9a81a3000c65540cf80062ffa066c003156d032e0018b90817f000c5d940bd80062ed205cc003177501be0018b1a809b000c584402d800629ca003c3a3000d004e05a8067005a27b465a8013072201bc53c894d19ce3012009c013009a24f45368ce717f1013605e8c0480270eac1008e7918f6004c65b402d816a32d403380b920720e6405a839f005a31ec10180b5009a02f66888a36809b02d45f7804d0eb23052016cfa52072080c0168759179902e64f680b58d9e019a052c4cf0149029e0018910814b150469686f70dde372435988ad082e2322037c3990af2028c65a806f18a1028e1008ed507ba08940a78283031a09fa037c201129a32dc5a8875900de080c618808f821e) (ReplayFast.packedGroup 6 0x44407837103fe38dc1898ee6803b019c0009139003e01a46a380291fee00b46aa801505ba04b40af801d07b900b62b5845f00ae0eea014cd55002a0b740968d4707ba007c034856d001a057c00ec14f02a900661a5874c802b3e545c1400da2720002002c5e914c900060008a348007000c602800108c9000e4a6801500060014018800d0032155c13185791c164294780825900624294705829d1eee3e1c01a85a10b460fac7d7400d800228dc0508041001a00c42ab82630af2382c852825903720e7c1cc84f917461d6428088bd102500360068b55225e317a00ac94d000600745e68067000a00c413185791c16228c8528f0104b206e41cc801500521f3c8a98bca8053098c2bc839f1be200a41dd802d07ba11fc7c38674805b15e413180291c1600c4852825903720a74451881b0f8215bc40a828f0a4e2ea43ef40299c1600c485282590372228c2b4881b0f8220542938bca802b382c0d98031214a37c400c8131002a1f441148029077615a47c380ae8053037c166401d803a019a006c39f01a9000e001891504d200142bc80a11146382c1d1839917961ccc3df8ba2800b000451b40038002253451b80a10062098c2bc83a31be2382c00180050032016c1cc873317962e8c28081450fdd001610190390b4d000e2bc88a2800301c4002800d00060164000401d87462532000c005001a01c40018bc5003a2f0c03b814b1ab6000200ec0051779002e07185e9130100160338005073a00740058bc300ee019c6aa8f950d9200a455c8b8316162e4c5df828707ea01ba014c0771f2a15e403881031daa096c5b98b83048203f43c74005800a2f02005c07700ce0074002807100523314663800b000100a603380371789007602c8077003a00a4046802d19be005e00b8912805b00740168029011a00140338ab5125d00a6016801d00ee019c002841f083200a43d68e2f0d2e1a6c6d58dd10eba0434101806d1aa6043c593402980523edc0bc894e805b007486d874b19fa38bc0338005087a244a014cae9074623d200ec3cf00ee019c002801d00522e0c5b9820116aa1b245a9805f073a2cba014cf0f20962c7200ec077003a00a45c18f0f062a2fb2014c01d005215041e78067000a00b407b801b0d9201ec629402d95aa0e7457440298c5601da00ec01d22d62e0a00ec0771e1e2dca002c01d0052016401f8077005e00146fc86fd1b5601242ff8b831e1e0c54045802c8093150429188ad0ac6080c6a38d5303f900fe01f807700ce00bc7db8059078e107c1cf8ad4807f01dc01783c9070a001401f80491c2e3edc0878aed0d4630e2024c3730a460eaa01fc0531bf100a600e800500ee00a401f8c831886150426780931c7617fc101808f185100fe03b8067073201240168079007e2fb43be87ad0406354c597407980ee00142678775181a1d640788203011e2e0a016c0050aae01dc4aa89231266150426783f51c7605fc1018d530059012603380770aae10dc7878b831c22187c2ab852300ee080427c81fd0bfe231a014c08700cd0076033801d005201246408ccb07220002024c029003a148c024807700ce01c4026800b8722002a026c39119050126014801d0a4601dc0338071000200fc64183990146255403c8c0c805300745e180bf070a148c03b806700e22f14005c00b0a96055c70880290add007600e8bc3005e01240268b92809314041c280771cf2007c2bc8523086e01c4024825b16e60904446401d80ce025400e808787222e8200ec52301320074673807700ce35547ca809b010e24bc1cc8c28813723fc1cc8b3a803b01dc0338c431aaa0e647ca8b2f02a224cc00e8c1e813315e4291807700ce01c40908b72812b148c03b8067086e32041cc895307220ff425c8c5719ce302c1008f0f1c2213e4414861f199a0c0445a408b8a82148c03b80711e1e412c08781fb04b601b408a82031a4e2db203cc3f5187901de00689a880df047424e808a80bf10642a083b71f1d014e1ba86fc807f000462c400d801a019a012c41903110036006805300370e745e0400d87ba0094006803f092612ac25784a500be0e4400d8cb7190232fc07d8f83130e1064344850102ba332a00dc005003603ec65c8c7b197632cc032c5410afd006e002852323063a3400d85dd01ae36bc14e8b5916762d4c5ad851f1199017e62d8c5718a201e46294053804a2e4a015c39117ed0096006803f06e600045518025095600ac0298b7d079e017c76e8c0a80bf03ac0524053816200fa015caa306e600040158053072e303466580ad1905014e1b98001198d00ae0128aa3079e017c120802b15460e5c6058bf716962d3c8a884171a5d00965518e8506e6000465c83cf00be0904602401b9cd22784294400d80a600340008c590d9e0262006c05307220e74006801b01362f1200dc00d17421b2401f80430036152c70881590e9a3a9200dc03f198e2d646608ee103a201dc341823b0d163e644628c38801b00fc012806f001a006c0328bc50a9619a2032c1d50175006e59d8ea317ed0036037805d0036320c5fb816d03aa30a40068fc101f21a1a00dcbc50a9605b400d8eb704061a2404a806480df31fc6048cc70a963adc334868922d205b400d8c350406227a029c03f00de0e441ce809f007e00945e08053174236a4065821f1615014e34b86990d16))) (q (q (ReplayFast.packedGroup 6 0x333c009856d045900461ce8bc10022013400c80010a46001426480911c2225241c8800f1ae600cc640820f00c21a446998dc90476158429f85928033001c0154011800e00ac2918005099207e41c88c8109e60152002c39d001602440168bc1005220dc1ee839f004200141c88019095612bc00f80d71096004400380011b6e1fac2fd80ef1226075404e84d9010a008c7ba8129040600bc1dd813b0ad608a43fa86cb1b6626d2016c029106e024400083dd1ab6116c00e8005227204ec01783ba803f000400384af02920cfc04091a7003d00a61ee84af0002001c014839f03f600141c8801907ba2f04425816320be422c6a585d520ee0e0c2cc80090102020c7c4814320e20b5c117817680530e7c02a891280330004399851f0076020a009c2070f650046000803b035e020a007c001036e0064042400587ba00040038091000a00747fb8d5b073a116c1188315029e3dcc70880d7008e00a2002c001000e00b4048839f1226053c8128f731c22050c1ce89490e9a020400480110706422c00980050fea303c01c80370406003a01cc07f122500b62578091005a20dc1c88383073a00242558001000e42943a68f89006a45e42a58233024a0a343c640358aa217b2016c091005a167c2a983bb021617bc4b7839d07221472016c00100260014048839f09563dcc1ce839121c20dfc845874d22f200d40168001000e3dcc02989490e0e0a7c01c8235051202ac19340398002001c0298037002202040a48167065209ac037883c805b001c11981250f1a031c13540139a32152c2278056801f2f040038c85181e3a3c4fb400b96e6001e00080070016003c07f806720ae024470880ef002600b45e38bbf0c4e2162016c001001e03fc5e240138002003c07f8bc500020104033800f07ba050c0408039000e00b421b809101fe002c02e81171f3200f411190c5204a3844077801317422f1c67288cd178101060488bbe805b019c1ee84ab177900a60b38bc6801f019c0078bc300e6002a007c02d178a0e445d0839d178202447088bc3000202dc48986d5000e2efc210806515dd002e00080671352002c01483dc80172f0c0008067016e244c048802d00160e440208e11008a003c033800b00820e744f8400f93de003c4fa404580ce002c4fb804180020e74009810904023c3c7088d5b1a8e058c096804504e209cc1ee814d00810116000808502860f72020c2c91b8d002e005801381ca0002005c0670d9e155c0168091000e010414f836b00263394005828104023c3c01e8045057601d2022c0670d9e0f7425785570082002c78780451876001c30f836b00a60552022c55700ce0f7425786cf0082002c787861f000e02441b580530322059a009c001005a024400380b7222e0eac04180b9007a004c1dd400b8002019c367804106d60f742578557005a0244511800713ee0124005859d0b46056c2aa83bb130a0112024c6cf1a8617a4022400b87ba12bc3678091086a0eec02c800b07f6011615088a880830404000402d80023dcc74d809107ba3844016403d919613042f64007800e019a016c0010212410c1288085090214742cf85512165001e7088001000e094409480848027000401e8eeb071d003e03289d8800f001c291802d008a38c40004007800202dc020875b0102003c00483dd0026001c6b083ab08b60e0a003c00100260104042808107ba0044004800f02121d6c28f8077012218f401691170706422c02483b90866131c532804b01c204140a7814d011217146e382c904e2001a025c001008202041ee8013001201dc084875b0a3e445c1c1802d001e0214024843314ca422c01c80b701ba046c1b385d120360cb4138884b00f1012607481391859004e000802d0082020400780491a6e0f743ad8077012218f405b83bb075610cc4e4913900960384082814f09ea3af411b8012809700040488041010200b40078049218244e43ad80b707560eec69b81090a3e01dc48980dd02360d9c2e880c1009e166c27180e31f36012a027c00101220104040802d001e012486083bb00ee046c1b385d10182037489c84311a6e00e4008800902121d6c28f80b712260324027821b00a2012e0b3804b00f210b44194079805a0112024c3b9097a363c074404182520002016c0010252000403b8049016e1d6c040800f001201e402080e9075600040168ef5070501e60008081007201dc084807904360a9a03cc001044601e42b9854f006901e600080770092020405b8223001e042403c82831f36174203cc30902c101de000824d026e0212024c0011f12000401c800f07ba04241538ce506c601240208e1102520dac07480e1077210c4219814d081215bc6bb861d0b660b22024c00106c601040078091072e04ac1ee8109218210a47a2804901d2116c03e810705023c648b24045800201dc03c8cc5073a44e47c4812918ae27cc0078009007202146c9824d19f2011203cc01b000244e44d4807380e62e4a03bc001196e32d489c839d13da01cc628407189e6139c0fd406f971608344d8404b93ba28244ce804b1415017e1cc891280b316644c0405382720b6a028c5e91a3901262a580508083060409b8343010900fe7c68376806f0df40cd403587723e24094800f010a03a41a18c2c805f13f44a3402d877238c402b40299daa3bec0a18dfa803f) (ReplayFast.packedGroup 4 0x260118009001639ec75191810dee26a4371800d19be03b4567401f800a00940488b5716a22d4c20c8497005e006c00f8001042e005200fc523003d00be00c802902321aac5524027978600962ab801d1352002c10785648007000c65c4001801602444d48e11001e00945e083970002208c4018bc502e6230c40f85350a621f0468986bf102a080c0be80610fce1a3419a82b11b62009c05440259c22003c4118bbf0c4e2f1a00ecbc3000a00743678b93004a2ef40488bbf16160fd426b8739005b38445e34025801a02440029197209603ac7088b93177a22dc01283f5007d00ae003814100550076101801d1aa6002c0168209161500b600e8203001601b46a98b13021e416200ec9a9003a083c005401d803a414c4d440138036004a015c02b1225006e00d89128057006c02d400182560002003c0071c4900a67c4800080434294000401fa22e000200ec0071815006e018800080330204000401381060002002c39d1c220012008c00703aa2dca002c00717820244002839f0022351c3528d5b1aba0c5400e891302c6003c1ee80070c3e053c3fa8ccd181e025c0ea887480230e7c48989a9003600440058e39070a004c00280911c2200cc5e14013800e00440058e39231e07542918043000a332c04884f300e238445ac8d3701de)) (q (ReplayFast.packedGroup 3 0x38445de8025000a002c4d480151aaa0f7412a84930012007a005cbbd0006132476d80f51571001e7088091001e000c00d91ab00be00a4019800b135246ac02f80130122006c0148e11001e00cc3998d3717820064010800720ae0f740a188328017006c00c80210026005c015806880072ef4001801d0015000e0018d5500173a144d44003804a024401686410016006c00c8029023200bc8d5800f00be00cc01880028067152c01a9178806300b400591ab1782007c26a800500d500be65f8cb715d6125c355400b805a007c0128bbd01b200261fa800b0122002400c802902321aac5758ae708321af47da80151351) (ReplayFast.packedGroup 1 0x16a019c0028b93004e000c2648007001200340148001004600440314009800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25591 : (runProg 6 (evenMask 217) (s25591,get4 s25591 0) p25591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h44 h56 h72 h74 h80 h85 h102 h103 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u10 := (R (R (R (R (R Z7220 u21 21) u44 44) u74 74) u85 85) u108 108)
  have good : Claims4 f s25591 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4876 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1041,Z7026,Z1041,Z1041⟩,⟨(R (R Z2167 u74 74) u108 108),Z7663,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,Z3181⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z5460 u56 56) u120 120),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z7156 u44 44) u108 108),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2418,(R (R Z7779 u44 44) u108 108),Z2418,Z2418⟩,Z3351⟩,⟨⟨(R Z695 u16 16),Z6800,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1518,(R (R Z7489 u21 21) u85 85),Z1518,Z1518⟩,Z2600,Z3649⟩,⟨⟨Z913,Z6924,Z913,Z913⟩,⟨(R u100 Z1754 100),(R (R Z7579 u21 21) u85 85),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2829 u56 56),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1135,Z7090,Z1135,Z1135⟩,⟨(R u37 Z2291 37),Z7691,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3209⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z5661,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u91 Z1387 91),Z7310,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2464,Z7806,Z2464,Z2464⟩,Z3415⟩,⟨⟨Z744,Z6819,Z744,Z744⟩,⟨Z1546,Z7507,Z1546,Z1546⟩,(R Z2646 u123 123),Z3724⟩,⟨⟨Z935,(R (R Z6960 u21 21) u85 85),Z935,Z935⟩,⟨(R u100 Z1860 100),(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u121 Z2940 121),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5115,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R (R Z7106 u21 21) u85 85),Z1158,Z1158⟩,⟨Z2342,Z7728,Z2342,Z2342⟩,Z3264⟩,⟨⟨Z565,(R (R Z5849 u56 56) u120 120),Z565,Z565⟩,⟨(R u91 Z1427 91),(R (R Z7330 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2525 121),(R (R Z7825 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3530⟩,⟨⟨(R u80 Z804 80),Z6857,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u91 Z1586 91),Z7537,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2703 37),Z3787⟩,⟨⟨Z990,Z6983,Z990,Z990⟩,⟨(R u37 Z1961 37),(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2980 121),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z5315,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1200 u85 85),Z7131,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2376 u102 102),Z7756,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3296⟩,⟨⟨(R Z665 u69 69),Z6727,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1502,Z7375,Z1502,Z1502⟩,⟨Z2574,Z7848,Z2574,Z2574⟩,Z3602⟩,⟨⟨(R u1 Z833 1),Z6874,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u80 Z1642 80),Z7555,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R (R Z2776 u38 38) u56 56),Z3835⟩,⟨⟨Z1021,Z7010,Z1021,Z1021⟩,⟨(R u121 Z2093 121),(R (R Z7631 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3112 57),(R (R Z4836 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4884 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z7033,Z1108,Z1108⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7669 u44 44) u108 108),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3195⟩,⟨⟨Z406,(R (R Z5505 u56 56) u120 120),Z406,Z406⟩,⟨Z1344,Z7161,Z1344,Z1344⟩,⟨(R Z2429 u103 103),Z7783,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3372⟩,⟨⟨Z705,(R (R Z6806 u21 21) u85 85),Z705,Z705⟩,⟨Z1530,(R (R Z7493 u21 21) u85 85),Z1530,Z1530⟩,(R Z2618 u59 59),Z3666⟩,⟨⟨Z921,Z6931,Z921,Z921⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7584 u21 21) u85 85),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2850,(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4903 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1139,Z7094,Z1139,Z1139⟩,⟨(R u101 Z2311 101),(R (R Z7698 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3234 u59 59)⟩,⟨⟨(R u27 Z522 27),(R (R Z5721 u56 56) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),Z7315,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2475,Z7810,Z2475,Z2475⟩,Z3445⟩,⟨⟨(R u80 Z752 80),Z6825,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1550,Z7516,Z1550,Z1550⟩,Z2656,Z3746⟩,⟨⟨(R u27 Z945 27),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u100 Z1867 100),(R (R Z7602 u21 21) u85 85),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u57 Z2947 57),(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z5163,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1180,Z7112,Z1180,Z1180⟩,⟨(R Z2351 u38 38),Z7742,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3270⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z5859 u56 56) u120 120),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1446,(R (R Z7336 u44 44) u108 108),Z1446,Z1446⟩,⟨Z2541,(R (R Z7829 u44 44) u108 108),Z2541,Z2541⟩,Z3546⟩,⟨⟨(R u80 Z813 80),Z6861,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u91 Z1596 91),Z7542,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 Z2714 37),Z3799⟩,⟨⟨Z1000,Z6990,Z1000,Z1000⟩,⟨(R u37 Z1971 37),(R (R Z7618 u21 21) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z3074 u59 59),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5359 u56 56) u120 120),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1212,Z7135,Z1212,Z1212⟩,⟨(R Z2380 u102 102),Z7761,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3309⟩,⟨⟨(R Z670 u69 69),Z6743,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1506,(R (R Z7379 u44 44) u108 108),Z1506,Z1506⟩,Z2580,Z3614⟩,⟨⟨(R u65 Z872 65),(R (R Z6888 u21 21) u85 85),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u80 Z1648 80),Z7562,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2786,Z3858⟩,⟨⟨Z1027,Z7014,Z1027,Z1027⟩,⟨(R u121 Z2106 121),Z7643,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3137 121),(R (R Z4846 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4888 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1112,Z7057,Z1112,Z1112⟩,⟨(R (R Z2219 u108 108) u123 123),Z7673,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3200⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z5583 u56 56) u120 120),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1356 u74 74) u89 89),Z7166,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2434 u103 103),(R (R Z7797 u44 44) u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3378⟩,⟨⟨(R u80 Z712 80),(R (R Z6810 u21 21) u85 85),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1536,(R (R Z7497 u21 21) u85 85),Z1536,Z1536⟩,Z2627,Z3691⟩,⟨⟨Z926,Z6949,Z926,Z926⟩,⟨(R u100 Z1845 100),(R (R Z7589 u21 21) u85 85),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2857 u103 103) u120 120),(R (R Z4755 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5073,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u85 85),(R (R Z7098 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z2320 101),(R (R Z7712 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3246⟩,⟨⟨(R u91 Z544 91),(R (R Z5749 u56 56) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1403 27),(R (R Z7321 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2482 u108 108),Z7816,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3465⟩,⟨⟨(R u80 Z757 80),Z6833,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u27 Z1560 27),Z7525,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u100 Z2676 100),Z3756⟩,⟨⟨(R u91 Z971 91),(R (R Z6968 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),(R (R Z7606 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2954 57),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5177,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1184,Z7116,Z1184,Z1184⟩,⟨Z2358,(R (R Z7748 u44 44) u108 108),Z2358,Z2358⟩,Z3277⟩,⟨⟨(R Z640 u5 5),(R (R Z5870 u56 56) u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1489,Z7347,Z1489,Z1489⟩,⟨Z2554,Z7833,Z2554,Z2554⟩,Z3572⟩,⟨⟨(R u80 Z822 80),(R (R Z6865 u44 44) u108 108),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1608,(R (R Z7546 u44 44) u108 108),Z1608,Z1608⟩,(R u101 Z2738 101),Z3814⟩,⟨⟨Z1005,Z6996,Z1005,Z1005⟩,⟨Z2011,(R (R Z7622 u21 21) u85 85),Z2011,Z2011⟩,Z3093,(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z300,(R (R Z5408 u56 56) u120 120),Z300,Z300⟩,⟨Z1228,Z7144,Z1228,Z1228⟩,⟨Z2389,Z7768,Z2389,Z2389⟩,(R Z3316 u120 120)⟩,⟨⟨(R u10 Z678 10),Z6767,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1510,Z7383,Z1510,Z1510⟩,Z2585,Z3633⟩,⟨⟨Z887,Z6896,Z887,Z887⟩,⟨Z1654,(R (R Z7570 u21 21) u85 85),Z1654,Z1654⟩,(R (R Z2802 u102 102) u120 120),Z3866⟩,⟨⟨Z1031,(R (R Z7018 u44 44) u108 108),Z1031,Z1031⟩,⟨Z2122,Z7647,Z2122,Z2122⟩,(R u121 Z3144 121),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4892 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1117 u21 21),Z7084,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u37 Z2278 37),Z7678,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3205⟩,⟨⟨(R u10 Z471 10),Z5606,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7172,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2443,(R (R Z7802 u44 44) u108 108),Z2443,Z2443⟩,Z3385⟩,⟨⟨Z724,(R (R Z6814 u21 21) u85 85),Z724,Z724⟩,⟨Z1540,Z7502,Z1540,Z1540⟩,(R Z2641 u123 123),Z3718⟩,⟨⟨Z931,Z6954,Z931,Z931⟩,⟨(R u100 Z1851 100),(R (R Z7593 u21 21) u85 85),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z2931 121),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5090,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,(R (R Z7102 u21 21) u85 85),Z1147,Z1147⟩,⟨Z2335,(R (R Z7716 u44 44) u108 108),Z2335,Z2335⟩,(R Z3259 u123 123)⟩,⟨⟨(R u91 Z554 91),(R (R Z5813 u56 56) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2503 57),(R (R Z7821 u44 44) u108 108),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3491⟩,⟨⟨Z765,Z6846,Z765,Z765⟩,⟨(R u27 Z1572 27),Z7530,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2688,Z3776⟩,⟨⟨(R u91 Z980 91),(R (R Z6975 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),(R (R Z7610 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2976 121),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5189 u56 56) u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1196 u85 85),Z7124,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2367,(R (R Z7752 u44 44) u108 108),Z2367,Z2367⟩,(R Z3288 u56 56)⟩,⟨⟨Z648,Z6719,Z648,Z648⟩,⟨(R (R Z1498 u85 85) u89 89),Z7364,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2563,Z7844,Z2563,Z2563⟩,Z3589⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6869,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1624,(R (R Z7550 u44 44) u108 108),Z1624,Z1624⟩,Z2758,Z3820⟩,⟨⟨Z1011,(R (R Z7002 u44 44) u108 108),Z1011,Z1011⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7626 u21 21) u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R (R Z3101 u108 108) u123 123),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z5432,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1248 u72 72),(R (R Z7152 u44 44) u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2404,Z7775,Z2404,Z2404⟩,Z3322⟩,⟨⟨(R u10 Z688 10),(R (R Z6793 u21 21) u85 85),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1514,Z7388,Z1514,Z1514⟩,Z2590,Z3641⟩,⟨⟨(R Z904 u2 2),Z6918,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38),(R (R Z7574 u21 21) u85 85),(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38),(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38)⟩,Z2806,Z3875⟩,⟨⟨Z1035,Z7022,Z1035,Z1035⟩,⟨Z2160,Z7654,Z2160,Z2160⟩,Z3172,(R (R Z4869 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,Z7027,Z1095,Z1095⟩,⟨(R (R Z2169 u74 74) u108 108),Z7664,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,Z3186⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5462,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z7157 u44 44) u108 108),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2420,(R (R Z7780 u44 44) u108 108),Z2420,Z2420⟩,Z3352⟩,⟨⟨(R u80 Z699 80),Z6802,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1520,(R (R Z7490 u21 21) u85 85),Z1520,Z1520⟩,Z2604,Z3661⟩,⟨⟨Z914,(R (R Z6925 u44 44) u108 108),Z914,Z914⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R Z2830 u56 56),Z3884⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),Z88,Z88⟩,⟨Z1136,Z7091,Z1136,Z1136⟩,⟨(R u101 Z2304 101),Z7693,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3210⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z5674,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u91 Z1388 91),Z7312,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u80 Z2465 80),Z7807,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3417⟩,⟨⟨(R Z747 u16 16),(R (R Z6822 u44 44) u108 108),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1547,Z7510,Z1547,Z1547⟩,Z2647,Z3742⟩,⟨⟨Z936,(R (R Z6961 u21 21) u85 85),Z936,Z936⟩,⟨(R u100 Z1863 100),(R (R Z7599 u21 21) u85 85),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u121 Z2942 121),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5116,Z141,Z141⟩,⟨Z1167,Z7108,Z1167,Z1167⟩,⟨Z2345,(R (R Z7734 u44 44) u108 108),Z2345,Z2345⟩,Z3265⟩,⟨⟨(R u10 Z579 10),(R (R Z5853 u56 56) u120 120),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1428 91),(R (R Z7331 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),(R (R Z7826 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3539⟩,⟨⟨(R u80 Z807 80),Z6858,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u91 Z1590 91),Z7538,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 Z2706 37),Z3789⟩,⟨⟨Z992,(R (R Z6985 u44 44) u108 108),Z992,Z992⟩,⟨(R u37 Z1962 37),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2981 121),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z5323 u56 56) u120 120),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1201,Z7132,Z1201,Z1201⟩,⟨(R Z2377 u102 102),Z7757,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3297⟩,⟨⟨(R Z666 u69 69),(R (R Z6735 u21 21) u85 85),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1503,Z7376,Z1503,Z1503⟩,Z2577,Z3603⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z6877,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1643,Z7557,Z1643,Z1643⟩,(R (R Z2777 u38 38) u56 56),Z3837⟩,⟨⟨Z1022,Z7011,Z1022,Z1022⟩,⟨(R u121 Z2096 121),(R (R Z7632 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3123 57),(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,Z7036,Z1109,Z1109⟩,⟨Z2207,(R (R Z7670 u44 44) u108 108),Z2207,Z2207⟩,Z3196⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z5538 u56 56) u120 120),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1348,Z7162,Z1348,Z1348⟩,⟨(R Z2430 u103 103),Z7786,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3373⟩,⟨⟨Z706,(R (R Z6807 u21 21) u85 85),Z706,Z706⟩,⟨Z1533,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z1533,Z1533⟩,Z2621,Z3670⟩,⟨⟨Z922,(R (R Z6946 u21 21) u85 85),Z922,Z922⟩,⟨(R u100 Z1799 100),(R (R Z7585 u21 21) u85 85),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2853 u103 103) u120 120),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5065,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,(R (R Z7095 u21 21) u85 85),Z1140,Z1140⟩,⟨(R u101 Z2313 101),Z7699,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3237 u59 59)⟩,⟨⟨(R u27 Z524 27),(R (R Z5734 u56 56) u120 120),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1399 27),Z7316,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u80 Z2476 80),Z7811,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3449⟩,⟨⟨(R u80 Z753 80),Z6826,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1551,Z7520,Z1551,Z1551⟩,Z2662,Z3749⟩,⟨⟨(R u27 Z951 27),(R (R Z6965 u21 21) u85 85),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z7603 u21 21) u85 85),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u57 Z2948 57),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z5165,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨Z1181,Z7113,Z1181,Z1181⟩,⟨(R Z2353 u38 38),Z7743,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3271⟩,⟨⟨Z618,(R (R Z5863 u56 56) u120 120),Z618,Z618⟩,⟨(R (R Z1469 u21 21) u25 25),Z7341,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2544,(R (R Z7830 u44 44) u108 108),Z2544,Z2544⟩,Z3547⟩,⟨⟨(R u80 Z815 80),Z6862,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u91 Z1597 91),Z7543,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2729 101),Z3810⟩,⟨⟨Z1001,Z6993,Z1001,Z1001⟩,⟨(R u37 Z1972 37),(R (R Z7619 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z3075 u44 44) u59 59),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z5386 u56 56) u120 120),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z7138 u44 44) u108 108),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2381 u102 102),Z7762,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R Z3312 u120 120)⟩,⟨⟨Z671,Z6745,Z671,Z671⟩,⟨Z1507,(R (R Z7380 u44 44) u108 108),Z1507,Z1507⟩,Z2582,Z3615⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z6891,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u80 Z1649 80),(R (R Z7567 u21 21) u85 85),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2788,Z3859⟩,⟨⟨Z1028,Z7015,Z1028,Z1028⟩,⟨(R u121 Z2109 121),Z7644,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3138 121),(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4889 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z7061 u44 44) u108 108),Z1113,Z1113⟩,⟨(R (R Z2220 u108 108) u123 123),Z7674,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3201⟩,⟨⟨(R u10 Z460 10),Z5587,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7167,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2435,(R (R Z7798 u44 44) u108 108),Z2435,Z2435⟩,Z3380⟩,⟨⟨(R u80 Z713 80),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1537,(R (R Z7498 u21 21) u85 85),Z1537,Z1537⟩,Z2630,Z3692⟩,⟨⟨Z927,Z6951,Z927,Z927⟩,⟨(R u100 Z1847 100),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R Z2858 u103 103),(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5084 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u85 85),(R (R Z7099 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z2322 101),(R (R Z7713 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3251⟩,⟨⟨(R u91 Z546 91),(R (R Z5798 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1404 27),(R (R Z7322 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2490 57),(R (R Z7818 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3483⟩,⟨⟨(R u80 Z758 80),(R (R Z6841 u44 44) u108 108),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1565 27),Z7526,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u100 Z2681 100),Z3758⟩,⟨⟨(R u91 Z973 91),(R (R Z6969 u21 21) u85 85),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),(R (R Z7607 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2973 121),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨Z181,(R (R Z5179 u56 56) u120 120),Z181,Z181⟩,⟨Z1193,Z7118,Z1193,Z1193⟩,⟨Z2359,(R (R Z7749 u44 44) u108 108),Z2359,Z2359⟩,Z3280⟩,⟨⟨(R Z642 u5 5),(R (R Z5871 u56 56) u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R Z1494 u85 85) u89 89),Z7349,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2555,Z7835,Z2555,Z2555⟩,Z3575⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z6866 u44 44) u108 108),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1615,(R (R Z7547 u44 44) u108 108),Z1615,Z1615⟩,(R u101 Z2740 101),Z3816⟩,⟨⟨Z1006,Z6997,Z1006,Z1006⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7623 u21 21) u85 85),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z3096,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z5412 u56 56) u120 120),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1229,(R (R Z7145 u44 44) u108 108),Z1229,Z1229⟩,⟨Z2392,(R (R Z7769 u44 44) u108 108),Z2392,Z2392⟩,Z3317⟩,⟨⟨Z679,Z6769,Z679,Z679⟩,⟨Z1511,Z7384,Z1511,Z1511⟩,Z2586,Z3635⟩,⟨⟨Z890,Z6897,Z890,Z890⟩,⟨Z1712,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z1712,Z1712⟩,(R (R Z2803 u102 102) u120 120),Z3868⟩,⟨⟨Z1032,(R (R Z7019 u44 44) u108 108),Z1032,Z1032⟩,⟨Z2134,Z7648,Z2134,Z2134⟩,(R u121 Z3149 121),(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1132,Z7085,Z1132,Z1132⟩,⟨(R u37 Z2281 37),Z7680,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3206⟩,⟨⟨(R u10 Z472 10),(R (R Z5643 u56 56) u120 120),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1379 91),(R (R Z7307 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2449,Z7803,Z2449,Z2449⟩,Z3388⟩,⟨⟨Z735,(R (R Z6815 u21 21) u85 85),Z735,Z735⟩,⟨Z1542,Z7504,Z1542,Z1542⟩,(R Z2642 u123 123),Z3719⟩,⟨⟨Z932,Z6957,Z932,Z932⟩,⟨(R u100 Z1854 100),(R (R Z7594 u21 21) u85 85),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u121 Z2932 121),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5091,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z7103 u21 21) u85 85),Z1148,Z1148⟩,⟨Z2336,(R (R Z7717 u44 44) u108 108),Z2336,Z2336⟩,(R Z3260 u123 123)⟩,⟨⟨(R u91 Z555 91),(R (R Z5839 u56 56) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),(R (R Z7326 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2516 121),(R (R Z7822 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3495⟩,⟨⟨Z768,(R (R Z6849 u44 44) u108 108),Z768,Z768⟩,⟨(R u91 Z1580 91),(R (R Z7532 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u100 Z2689 100),Z3780⟩,⟨⟨(R u91 Z982 91),Z6976,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R Z7611 u21 21) u85 85),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2977 121),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5191,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1197 u85 85),Z7126,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2368,(R (R Z7753 u44 44) u108 108),Z2368,Z2368⟩,Z3291⟩,⟨⟨Z651,Z6721,Z651,Z651⟩,⟨(R (R Z1499 u85 85) u89 89),Z7365,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2568,Z7845,Z2568,Z2568⟩,Z3591⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z6870,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R Z1629 u16 16),(R (R Z7551 u44 44) u108 108),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2760,Z3823⟩,⟨⟨Z1016,Z7007,Z1016,Z1016⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7627 u21 21) u85 85),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R (R Z3102 u108 108) u123 123),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5441,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1249 u120 120),(R (R Z7153 u44 44) u108 108),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2406,(R (R Z7776 u44 44) u108 108),Z2406,Z2406⟩,Z3326⟩,⟨⟨(R u10 Z689 10),Z6794,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1515,Z7390,Z1515,Z1515⟩,Z2591,Z3642⟩,⟨⟨(R Z906 u2 2),Z6920,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u38 38),(R (R Z7575 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u38 38),(R (R (R Z1737 u2 2) u33 33) u38 38)⟩,Z2819,Z3876⟩,⟨⟨Z1038,Z7023,Z1038,Z1038⟩,⟨(R Z2164 u108 108),Z7658,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3173,(R (R Z4870 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4882 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1106,Z7029,Z1106,Z1106⟩,⟨Z2170,(R (R Z7667 u44 44) u108 108),Z2170,Z2170⟩,Z3192⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z5490 u56 56) u120 120),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1307,Z7158,Z1307,Z1307⟩,⟨Z2421,(R (R Z7781 u44 44) u108 108),Z2421,Z2421⟩,Z3353⟩,⟨⟨(R u80 Z700 80),Z6803,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1526,(R (R Z7491 u21 21) u85 85),Z1526,Z1526⟩,(R Z2615 u59 59),Z3663⟩,⟨⟨Z918,Z6926,Z918,Z918⟩,⟨Z1765,(R (R Z7582 u21 21) u85 85),Z1765,Z1765⟩,(R Z2831 u56 56),Z3890⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4901 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1137,Z7092,Z1137,Z1137⟩,⟨(R u101 Z2307 101),Z7695,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3211⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z5677,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u91 Z1390 91),(R (R Z7313 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u80 Z2470 80),Z7808,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3441⟩,⟨⟨(R Z749 u16 16),Z6823,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1548,Z7512,Z1548,Z1548⟩,Z2649,Z3743⟩,⟨⟨(R u27 Z938 27),(R (R Z6962 u21 21) u85 85),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R Z7600 u21 21) u85 85),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨Z149,(R (R Z5123 u56 56) u120 120),Z149,Z149⟩,⟨Z1168,Z7109,Z1168,Z1168⟩,⟨Z2348,Z7735,Z2348,Z2348⟩,Z3267⟩,⟨⟨(R u80 Z596 80),(R (R Z5857 u56 56) u120 120),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1429 91),Z7333,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2532 121),(R (R Z7827 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3542⟩,⟨⟨(R u80 Z809 80),Z6859,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u91 Z1591 91),(R (R Z7539 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2708 37),Z3791⟩,⟨⟨Z995,Z6986,Z995,Z995⟩,⟨(R u37 Z1969 37),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2982 121),(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R (R Z5348 u56 56) u120 120),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1202,Z7133,Z1202,Z1202⟩,⟨Z2378,Z7758,Z2378,Z2378⟩,Z3303⟩,⟨⟨(R Z668 u69 69),Z6738,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1504,(R (R Z7377 u44 44) u108 108),Z1504,Z1504⟩,Z2578,Z3604⟩,⟨⟨(R u65 Z859 65),Z6883,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u80 Z1644 80),Z7559,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2778 u38 38),Z3839⟩,⟨⟨Z1025,Z7012,Z1025,Z1025⟩,⟨(R u121 Z2100 121),Z7633,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3132 121),(R (R Z4840 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4886 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,Z7054,Z1110,Z1110⟩,⟨Z2211,(R (R Z7671 u44 44) u108 108),Z2211,Z2211⟩,Z3198⟩,⟨⟨(R u65 Z443 65),(R (R Z5577 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z7163,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2432 u103 103),Z7789,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3375⟩,⟨⟨Z707,(R (R Z6808 u21 21) u85 85),Z707,Z707⟩,⟨Z1534,(R (R Z7495 u21 21) u85 85),Z1534,Z1534⟩,Z2623,Z3689⟩,⟨⟨Z924,Z6947,Z924,Z924⟩,⟨(R u100 Z1801 100),(R (R Z7586 u21 21) u85 85),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R (R Z2855 u103 103) u120 120),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5066,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1141,(R (R Z7096 u21 21) u85 85),Z1141,Z1141⟩,⟨(R u101 Z2316 101),Z7700,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3239⟩,⟨⟨(R u27 Z531 27),(R (R Z5739 u56 56) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),Z7319,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u80 Z2477 80),Z7814,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3452⟩,⟨⟨(R u80 Z754 80),Z6829,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1552,Z7522,Z1552,Z1552⟩,(R (R Z2670 u36 36) u56 56),Z3750⟩,⟨⟨(R u27 Z954 27),(R (R Z6966 u21 21) u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z7604 u21 21) u85 85),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R u57 Z2949 57),(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z5171,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1182,Z7114,Z1182,Z1182⟩,⟨(R Z2354 u38 38),Z7745,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3274⟩,⟨⟨Z619,(R (R Z5865 u56 56) u120 120),Z619,Z619⟩,⟨(R Z1470 u25 25),Z7343,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2547,(R (R Z7831 u44 44) u108 108),Z2547,Z2547⟩,Z3550⟩,⟨⟨(R u80 Z816 80),(R (R Z6863 u44 44) u108 108),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u91 Z1598 91),Z7544,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2732 101),Z3811⟩,⟨⟨Z1002,(R (R Z6994 u44 44) u108 108),Z1002,Z1002⟩,⟨(R u37 Z1973 37),(R (R Z7620 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3076 u44 44) u59 59),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z5399 u56 56) u120 120),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1225 u8 8) u56 56),Z7139,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2386,Z7764,Z2386,Z2386⟩,(R Z3314 u120 120)⟩,⟨⟨(R u10 Z676 10),Z6765,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1508,(R (R Z7381 u44 44) u108 108),Z1508,Z1508⟩,Z2583,Z3620⟩,⟨⟨Z883,(R (R Z6894 u44 44) u108 108),Z883,Z883⟩,⟨(R u80 Z1651 80),(R (R Z7568 u21 21) u85 85),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2797,Z3860⟩,⟨⟨Z1029,(R (R Z7016 u44 44) u108 108),Z1029,Z1029⟩,⟨(R Z2112 u97 97),(R (R Z7645 u44 44) u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z3142 121),(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1114,Z7062,Z1114,Z1114⟩,⟨(R (R Z2221 u108 108) u123 123),Z7675,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3202⟩,⟨⟨(R u10 Z463 10),(R (R Z5594 u56 56) u120 120),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R (R Z1358 u74 74) u89 89),Z7168,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2437,(R (R Z7800 u44 44) u108 108),Z2437,Z2437⟩,Z3382⟩,⟨⟨Z717,(R (R Z6812 u21 21) u85 85),Z717,Z717⟩,⟨Z1538,(R (R Z7499 u21 21) u85 85),Z1538,Z1538⟩,Z2632,Z3694⟩,⟨⟨Z929,(R (R Z6952 u44 44) u108 108),Z929,Z929⟩,⟨(R u100 Z1848 100),(R (R Z7591 u21 21) u85 85),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z2926 57),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5085,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u85 85),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2325,(R (R Z7714 u44 44) u108 108),Z2325,Z2325⟩,Z3257⟩,⟨⟨(R u91 Z548 91),Z5805,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),(R (R Z7323 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u57 Z2497 57),(R (R Z7819 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3486⟩,⟨⟨(R u80 Z759 80),Z6842,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u27 Z1566 27),Z7528,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u100 Z2683 100),Z3760⟩,⟨⟨(R u91 Z977 91),(R (R Z6970 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),(R (R Z7608 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2974 121),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5183 u56 56) u120 120),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1194,(R (R Z7121 u44 44) u108 108),Z1194,Z1194⟩,⟨Z2361,(R (R Z7750 u44 44) u108 108),Z2361,Z2361⟩,Z3283⟩,⟨⟨(R Z643 u5 5),Z6717,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7355 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2557,Z7836,Z2557,Z2557⟩,Z3577⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z6867 u44 44) u108 108),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1617,(R (R Z7548 u44 44) u108 108),Z1617,Z1617⟩,(R Z2748 u85 85),Z3817⟩,⟨⟨Z1008,Z6999,Z1008,Z1008⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7624 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R (R Z3099 u108 108) u123 123),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z5413 u56 56) u120 120),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1232,Z7146,Z1232,Z1232⟩,⟨Z2401,Z7771,Z2401,Z2401⟩,Z3319⟩,⟨⟨Z680,(R (R Z6772 u44 44) u108 108),Z680,Z680⟩,⟨Z1512,Z7386,Z1512,Z1512⟩,Z2587,Z3637⟩,⟨⟨Z896,Z6899,Z896,Z896⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z7572 u21 21) u85 85),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R Z2804 u102 102),Z3873⟩,⟨⟨Z1033,(R (R Z7020 u44 44) u108 108),Z1033,Z1033⟩,⟨(R u10 Z2135 10),Z7649,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z3150 121),(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z4895 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,(R (R Z7088 u44 44) u108 108),Z1133,Z1133⟩,⟨(R u37 Z2284 37),Z7688,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3207⟩,⟨⟨(R u10 Z475 10),(R (R Z5649 u56 56) u120 120),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1380 91),Z7308,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2458 u16 16) u44 44),Z7804,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3390⟩,⟨⟨Z739,(R (R Z6816 u21 21) u85 85),Z739,Z739⟩,⟨Z1544,(R (R Z7505 u44 44) u108 108),Z1544,Z1544⟩,(R Z2644 u123 123),Z3721⟩,⟨⟨Z933,Z6958,Z933,Z933⟩,⟨(R u100 Z1856 100),(R (R Z7595 u21 21) u85 85),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u121 Z2933 121),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5098 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,(R (R Z7104 u21 21) u85 85),Z1154,Z1154⟩,⟨Z2339,Z7719,Z2339,Z2339⟩,(R Z3262 u123 123)⟩,⟨⟨(R u91 Z557 91),(R (R Z5847 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),(R (R Z7327 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2519 121),(R (R Z7823 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3508⟩,⟨⟨Z770,Z6850,Z770,Z770⟩,⟨(R u91 Z1584 91),Z7533,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2695 u120 120),Z3784⟩,⟨⟨Z985,Z6978,Z985,Z985⟩,⟨(R u37 Z1959 37),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2978 121),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5199,Z247,Z247⟩,⟨(R Z1198 u85 85),Z7128,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2371,Z7754,Z2371,Z2371⟩,Z3293⟩,⟨⟨Z654,Z6723,Z654,Z654⟩,⟨Z1500,Z7366,Z1500,Z1500⟩,⟨Z2571,Z7846,Z2571,Z2571⟩,Z3596⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z6872,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u80 Z1635 80),Z7552,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2762,Z3824⟩,⟨⟨Z1018,Z7008,Z1018,Z1018⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z7628 u21 21) u85 85),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,(R (R Z3103 u108 108) u123 123),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨Z343,Z5443,Z343,Z343⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z7154 u44 44) u108 108),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2407,(R (R Z7777 u44 44) u108 108),Z2407,Z2407⟩,Z3327⟩,⟨⟨(R u10 Z690 10),Z6795,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1516,Z7394,Z1516,Z1516⟩,Z2593,Z3644⟩,⟨⟨(R Z909 u2 2),Z6921,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u100 Z1752 100),(R (R Z7576 u21 21) u85 85),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2821,Z3879⟩,⟨⟨Z1039,Z7024,Z1039,Z1039⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z7660 u44 44) u108 108),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,Z3174,(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R Z4883 u8 8) u72 72),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨Z1107,Z7030,Z1107,Z1107⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7668 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3193⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z5503 u56 56) u120 120),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u10 Z1324 10),Z7159,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2427,Z7782,Z2427,Z2427⟩,Z3359⟩,⟨⟨(R u80 Z701 80),Z6804,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1527,(R (R Z7492 u21 21) u85 85),Z1527,Z1527⟩,(R Z2616 u59 59),Z3665⟩,⟨⟨Z920,Z6927,Z920,Z920⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z7583 u21 21) u85 85),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,Z2845,Z3891⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4902 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1138,Z7093,Z1138,Z1138⟩,⟨(R u101 Z2310 101),Z7696,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3219⟩,⟨⟨(R u27 Z518 27),(R (R Z5704 u56 56) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7314,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u80 Z2471 80),Z7809,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3443⟩,⟨⟨(R u80 Z751 80),Z6824,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1549,(R (R Z7515 u44 44) u108 108),Z1549,Z1549⟩,Z2651,Z3745⟩,⟨⟨(R u27 Z941 27),(R (R Z6963 u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z7601 u21 21) u85 85),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2946,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z5127,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R Z1170 u21 21),(R (R Z7111 u44 44) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2350 u38 38),Z7740,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3268⟩,⟨⟨(R u80 Z608 80),(R (R Z5858 u56 56) u120 120),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1430 91),Z7334,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2537 u97 97),(R (R Z7828 u44 44) u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3545⟩,⟨⟨(R u80 Z810 80),Z6860,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u91 Z1592 91),Z7541,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 Z2712 37),Z3792⟩,⟨⟨Z999,Z6988,Z999,Z999⟩,⟨(R u37 Z1970 37),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z3073 u44 44) u59 59),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5354,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1206,Z7134,Z1206,Z1206⟩,⟨(R Z2379 u102 102),Z7759,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3306⟩,⟨⟨(R Z669 u69 69),(R (R Z6741 u44 44) u108 108),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1505,(R (R Z7378 u44 44) u108 108),Z1505,Z1505⟩,Z2579,Z3613⟩,⟨⟨(R u65 Z866 65),Z6887,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u80 Z1646 80),Z7560,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R (R Z2779 u38 38) u56 56),Z3854⟩,⟨⟨Z1026,Z7013,Z1026,Z1026⟩,⟨(R u121 Z2102 121),(R (R Z7636 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3136 121),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4887 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1111,(R (R Z7055 u21 21) u85 85),Z1111,Z1111⟩,⟨Z2214,(R (R Z7672 u44 44) u108 108),Z2214,Z2214⟩,Z3199⟩,⟨⟨(R u65 Z450 65),(R (R Z5582 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1355 u89 89),Z7165,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2433 u103 103),Z7790,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3376⟩,⟨⟨(R u80 Z711 80),(R (R Z6809 u21 21) u85 85),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1535,(R (R Z7496 u21 21) u85 85),Z1535,Z1535⟩,Z2626,Z3690⟩,⟨⟨Z925,Z6948,Z925,Z925⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7588 u21 21) u85 85),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R Z2856 u103 103) u120 120),(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5072,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1142 u85 85),(R (R Z7097 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z2317 101),(R (R Z7705 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3245⟩,⟨⟨(R u91 Z541 91),(R (R Z5747 u56 56) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1402 27),(R (R Z7320 u21 21) u85 85),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u80 Z2481 80),Z7815,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3463⟩,⟨⟨(R u80 Z755 80),(R (R Z6832 u44 44) u108 108),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1559 27),(R (R Z7524 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2673 u36 36) u56 56),Z3752⟩,⟨⟨(R u91 Z967 91),(R (R Z6967 u21 21) u85 85),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R u57 Z2952 57),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z5174 u56 56) u120 120),Z175,Z175⟩,⟨Z1183,Z7115,Z1183,Z1183⟩,⟨Z2356,Z7747,Z2356,Z2356⟩,Z3276⟩,⟨⟨Z621,(R (R Z5869 u56 56) u120 120),Z621,Z621⟩,⟨Z1476,(R (R Z7346 u44 44) u108 108),Z1476,Z1476⟩,⟨Z2553,(R (R Z7832 u44 44) u108 108),Z2553,Z2553⟩,Z3551⟩,⟨⟨(R u80 Z819 80),(R (R Z6864 u44 44) u108 108),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1606,Z7545,Z1606,Z1606⟩,(R u101 Z2734 101),Z3813⟩,⟨⟨Z1003,Z6995,Z1003,Z1003⟩,⟨(R u37 Z1974 37),(R (R Z7621 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3089,(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5404 u56 56) u120 120),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7140,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2388,Z7765,Z2388,Z2388⟩,(R Z3315 u120 120)⟩,⟨⟨(R u10 Z677 10),(R (R Z6766 u21 21) u85 85),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1509,(R (R Z7382 u44 44) u108 108),Z1509,Z1509⟩,Z2584,Z3632⟩,⟨⟨Z884,Z6895,Z884,Z884⟩,⟨(R u80 Z1652 80),(R (R Z7569 u21 21) u85 85),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R (R Z2800 u102 102) u120 120),Z3861⟩,⟨⟨Z1030,(R (R Z7017 u44 44) u108 108),Z1030,Z1030⟩,⟨Z2117,Z7646,Z2117,Z2117⟩,(R u121 Z3143 121),(R (R Z4854 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4891 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R (R Z7082 u21 21) u85 85),Z1115,Z1115⟩,⟨Z2276,Z7676,Z2276,Z2276⟩,Z3204⟩,⟨⟨(R u10 Z466 10),Z5596,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u27 Z1363 27),Z7169,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2438,(R (R Z7801 u44 44) u108 108),Z2438,Z2438⟩,Z3384⟩,⟨⟨(R Z722 u74 74),(R (R Z6813 u21 21) u85 85),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1539,(R (R Z7500 u21 21) u85 85),Z1539,Z1539⟩,Z2639,Z3696⟩,⟨⟨Z930,Z6953,Z930,Z930⟩,⟨(R u100 Z1850 100),(R (R Z7592 u21 21) u85 85),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5089,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1146 u85 85),(R (R Z7101 u21 21) u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2329,(R (R Z7715 u44 44) u108 108),Z2329,Z2329⟩,(R Z3258 u123 123)⟩,⟨⟨(R u91 Z550 91),(R (R Z5812 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),(R (R Z7324 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u57 Z2499 57),(R (R Z7820 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3489⟩,⟨⟨Z764,Z6843,Z764,Z764⟩,⟨(R u27 Z1570 27),Z7529,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u100 Z2687 100),Z3763⟩,⟨⟨(R u91 Z979 91),Z6972,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7609 u21 21) u85 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2975 121),(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5187 u56 56) u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1195 u85 85),Z7122,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2365,(R (R Z7751 u44 44) u108 108),Z2365,Z2365⟩,(R Z3285 u56 56)⟩,⟨⟨Z647,(R (R Z6718 u21 21) u85 85),Z647,Z647⟩,⟨(R Z1496 u89 89),(R (R Z7363 u44 44) u108 108),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2560,Z7842,Z2560,Z2560⟩,Z3579⟩,⟨⟨(R u80 Z826 80),(R (R Z6868 u44 44) u108 108),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1621,(R (R Z7549 u44 44) u108 108),Z1621,Z1621⟩,Z2753,Z3818⟩,⟨⟨Z1009,Z7000,Z1009,Z1009⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7625 u21 21) u85 85),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R Z3100 u123 123),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z5431,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1238,Z7150,Z1238,Z1238⟩,⟨Z2403,Z7774,Z2403,Z2403⟩,Z3321⟩,⟨⟨Z681,Z6774,Z681,Z681⟩,⟨Z1513,Z7387,Z1513,Z1513⟩,Z2589,Z3639⟩,⟨⟨Z898,Z6900,Z898,Z898⟩,⟨(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38),(R (R Z7573 u21 21) u85 85),(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38),(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38)⟩,(R (R Z2805 u102 102) u120 120),Z3874⟩,⟨⟨Z1034,(R (R Z7021 u44 44) u108 108),Z1034,Z1034⟩,⟨Z2148,(R (R Z7653 u44 44) u108 108),Z2148,Z2148⟩,Z3158,(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,Z7089,Z1134,Z1134⟩,⟨(R u37 Z2285 37),(R (R Z7690 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3208⟩,⟨⟨(R u10 Z478 10),(R (R Z5659 u56 56) u120 120),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1381 91),Z7309,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2463,Z7805,Z2463,Z2463⟩,Z3413⟩,⟨⟨Z742,(R (R Z6817 u21 21) u85 85),Z742,Z742⟩,⟨Z1545,Z7506,Z1545,Z1545⟩,(R Z2645 u123 123),Z3722⟩,⟨⟨Z934,(R (R Z6959 u21 21) u85 85),Z934,Z934⟩,⟨(R u100 Z1857 100),(R (R Z7596 u21 21) u85 85),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2939 121),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5111 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1156,(R (R Z7105 u21 21) u85 85),Z1156,Z1156⟩,⟨Z2341,Z7723,Z2341,Z2341⟩,(R Z3263 u123 123)⟩,⟨⟨(R u91 Z558 91),(R (R Z5848 u56 56) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),(R (R Z7328 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2523 121),(R (R Z7824 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3509⟩,⟨⟨Z776,(R (R Z6856 u44 44) u108 108),Z776,Z776⟩,⟨(R u91 Z1585 91),Z7535,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2700,Z3786⟩,⟨⟨Z989,Z6982,Z989,Z989⟩,⟨(R u37 Z1960 37),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2979 121),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z5282,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1199,(R (R Z7130 u44 44) u108 108),Z1199,Z1199⟩,⟨Z2374,Z7755,Z2374,Z2374⟩,Z3294⟩,⟨⟨Z657,(R (R Z6724 u44 44) u108 108),Z657,Z657⟩,⟨Z1501,Z7372,Z1501,Z1501⟩,⟨Z2573,Z7847,Z2573,Z2573⟩,Z3599⟩,⟨⟨Z830,Z6873,Z830,Z830⟩,⟨(R u80 Z1640 80),Z7554,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R (R Z2774 u38 38) u56 56),Z3830⟩,⟨⟨Z1019,(R (R Z7009 u44 44) u108 108),Z1019,Z1019⟩,⟨(R u57 Z2067 57),(R (R Z7629 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3106 57),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5452,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z7155 u44 44) u108 108),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2412,(R (R Z7778 u44 44) u108 108),Z2412,Z2412⟩,Z3341⟩,⟨⟨Z691,(R (R Z6799 u44 44) u108 108),Z691,Z691⟩,⟨Z1517,Z7396,Z1517,Z1517⟩,Z2594,Z3645⟩,⟨⟨Z910,Z6922,Z910,Z910⟩,⟨(R u100 Z1753 100),(R (R Z7578 u21 21) u85 85),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R Z2827 u56 56),Z3880⟩,⟨⟨Z1040,Z7025,Z1040,Z1040⟩,⟨(R (R Z2166 u74 74) u108 108),Z7662,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z3178,(R (R Z4874 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25591 ok25591)
