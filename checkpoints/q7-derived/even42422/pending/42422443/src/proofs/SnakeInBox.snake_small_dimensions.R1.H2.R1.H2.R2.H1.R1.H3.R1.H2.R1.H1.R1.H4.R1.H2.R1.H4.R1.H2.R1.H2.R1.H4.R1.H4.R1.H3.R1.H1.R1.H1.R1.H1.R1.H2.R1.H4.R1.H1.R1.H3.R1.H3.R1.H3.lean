import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s20733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956429316192) (lf 57349) (lf 57349)) (node (lf 93091568007182266614972436) (lf 108856348885000) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 140202833862875) (lf 70927023808577)) (node (node (lf 46732801187861) (lf 7822203199355556839452) (lf 46732801187861) (lf 46732801187861)) (node (lf 95509714830349899516968988) (lf 882808885621522446) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 131407277777123) (lf 3178813)) (node (node (lf 14832607389) (lf 7822284277342989189172) (lf 14832607389) (lf 14832607389)) (node (lf 56630687899719) (lf 990876589007536154) (lf 56630687899719) (lf 56630687899719)) (lf 139104396091565) (lf 3375481)) (node (node (lf 15503515811) (lf 882803943187972116) (lf 15503515811) (lf 15503515811)) (node (lf 121510330785989) (lf 14899216478) (lf 121510330785989) (lf 121510330785989)) (lf 16443547861) (lf 131954482970668))) (node (node (node (lf 1335443) (lf 1135043458626453624) (lf 1335443) (lf 1335443)) (node (lf 1466519) (lf 12616957960) (lf 1466519) (lf 1466519)) (lf 8657838175) (lf 3227913)) (node (node (lf 5838675991) (lf 6420241643651337650206) (lf 5838675991) (lf 5838675991)) (node (lf 139100905971885) (lf 14764703758) (lf 139100905971885) (lf 139100905971885)) (lf 66527500738601) (lf 3457353)) (node (node (lf 4362330137) (lf 1144046259633373248) (lf 4362330137) (lf 4362330137)) (node (lf 128106595147973) (lf 7305793462074738245692) (lf 128106595147973) (lf 128106595147973)) (lf 140203773485287) (lf 954870333587488792)) (node (node (lf 1342104577880981538) (lf 1062947929356861476) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 122609976631495) (lf 136905708437688) (lf 878307492533633076))) (node (node (node (lf 1105927) (lf 7822194189957278826520) (lf 1105927) (lf 1105927)) (node (lf 12953526453) (lf 1062977062656868360) (lf 12953526453) (lf 12953526453)) (lf 64328745918533) (lf 3195163)) (node (node (lf 12349284502) (lf 8412580081105698816040) (lf 12349284502) (lf 12349284502)) (node (lf 12819226783) (lf 90169885884436) (lf 12819226783) (lf 12819226783)) (lf 136905372803273) (lf 3162463)) (node (node (lf 1017911383462019235) (lf 9372063005305799114848) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 6375989319) (lf 8117459212916736180292) (lf 6375989319) (lf 6375989319)) (lf 958547) (lf 1135014318951071772)) (node (node (lf 130304812884133) (lf 16577511494) (lf 130304812884133) (lf 130304812884133)) (lf 14832853147) (lf 2072701) (lf 900827140743299136))) (node (node (node (lf 11544002692) (lf 1080987066072563736) (lf 11544002692) (lf 11544002692)) (node (lf 1126004372998078618) (lf 846761396367736846) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 134705812644005) (lf 3195179)) (node (node (lf 1946378261) (lf 9150368781461153497132) (lf 1946378261) (lf 1946378261)) (node (lf 581699) (lf 90170288537626) (lf 581699) (lf 581699)) (lf 16846266603) (lf 3244397)) (node (node (lf 95119098552453) (lf 98417296834574) (lf 95119098552453) (lf 95119098552453)) (node (lf 1843401) (lf 127556637229126) (lf 1843401) (lf 1843401)) (lf 8389599349) (lf 954870334661230632)) (node (node (lf 4362444841) (lf 1071977669606621276) (lf 4362444841) (lf 4362444841)) (lf 139103053766869) (lf 1139548161054703804) (lf 1117002671837872200)))) (node (node (node (node (lf 286727) (lf 1035953271707844708) (lf 286727) (lf 286727)) (node (lf 9002857885867424759972) (lf 127550328258568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123710025097375) (lf 70926889394241)) (node (node (lf 83418980840616371454885892) (lf 1080959578549895196) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139101174472891) (lf 1044938474622779406) (lf 139101174472891) (lf 139101174472891)) (lf 9076870068535266394310) (lf 3178821)) (node (node (lf 6375596059) (lf 9298167918430513791028) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489772093634) (lf 107763145932836) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1135039063399415980) (lf 3187075)) (node (node (lf 2751766537) (lf 81372450807828) (lf 2751766537) (lf 2751766537)) (node (lf 121510330671253) (lf 130857722298476) (lf 121510330671253) (lf 121510330671253)) (lf 1040503) (lf 878307492130979886))) (node (node (node (lf 1409359877) (lf 6198808653873847435288) (lf 1409359877) (lf 1409359877)) (node (lf 1368215) (lf 1062957271447273480) (lf 1368215) (lf 1368215)) (lf 6913040483) (lf 3162383)) (node (node (lf 10268893319) (lf 8264979101420431556638) (lf 10268893319) (lf 10268893319)) (node (lf 9298023808194401697948) (lf 15972810766) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 128108608659657) (lf 3342667)) (node (node (lf 6510092313) (lf 9371909869724328706120) (lf 6510092313) (lf 6510092313)) (node (lf 745551) (lf 8781532987974186729532) (lf 745551) (lf 745551)) (lf 9372026984762366017742) (lf 1135014318682636312)) (node (node (lf 1342130966965370914) (lf 12617932860) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 9076798001593970114710) (lf 8389615723) (lf 1035935128759353396))) (node (node (node (lf 4764852231) (lf 8264925054926368129048) (lf 4764852231) (lf 4764852231)) (node (lf 12953526425) (lf 693635708220506126) (lf 12953526425) (lf 12953526425)) (lf 107598382910851810972958756) (lf 3326235)) (node (node (lf 50031738740763) (lf 9371846801737359360040) (lf 50031738740763) (lf 50031738740763)) (node (lf 532541) (lf 8117450179329202356244) (lf 532541) (lf 532541)) (lf 9150666052579048063176) (lf 3514795)) (node (node (lf 55528357437477) (lf 12012601352) (lf 55528357437477) (lf 55528357437477)) (node (lf 6375989263) (lf 120959433146436) (lf 6375989263) (lf 6375989263)) (lf 2007267) (lf 878300893987373086)) (node (node (lf 1433647) (lf 14765416540) (lf 1433647) (lf 1433647)) (lf 14698569883) (lf 70926889361469) (lf 1026927930309902400))) (node (node (node (lf 1216014783430770703) (lf 6641539521041959993372) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 35738222026781) (lf 990876586591076366) (lf 35738222026781) (lf 35738222026781)) (lf 130307497435301) (lf 3326251)) (node (node (lf 51129237069845) (lf 8412580084404233699374) (lf 51129237069845) (lf 51129237069845)) (node (lf 1859779) (lf 107762474844186) (lf 1859779) (lf 1859779)) (lf 1941613) (lf 3162479)) (node (node (lf 8412526040113757855906) (lf 107764152565774) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5839167571) (lf 990900778263347270) (lf 5839167571) (lf 5839167571)) (lf 8389566549) (lf 131954482937896)) (node (node (lf 167130062766120) (lf 127555362357352) (lf 167130062766120) (lf 167130062766120)) (lf 139103322218653) (lf 2089087) (lf 1008922877850550356)))) (node (node (node (node (lf 548899) (lf 1144039662764933220) (lf 548899) (lf 548899)) (node (lf 93696104730989123072213014) (lf 81372450553864) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140202699579551) (lf 3227907)) (node (node (lf 6641530511650192507012) (lf 9298023790048298139676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 139100906021037) (lf 999906875724562446) (lf 139100906021037) (lf 139100906021037)) (lf 1908841) (lf 3293509)) (node (node (lf 52228882915343) (lf 9298167921729048674362) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 8781541981979301953572) (lf 1646665) (lf 1646665)) (lf 69826438291503) (lf 3473789)) (node (node (lf 89464347826474012186542088) (lf 10335182874) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 990909030104334484) (lf 2089207) (lf 1008913530592428078))) (node (node (node (lf 4630683653) (lf 7084252369413516525592) (lf 4630683653) (lf 4630683653)) (node (lf 1515577) (lf 14764703752) (lf 1515577) (lf 1515577)) (lf 15504007331) (lf 3293455)) (node (node (lf 10671546503) (lf 7084333443002902364200) (lf 10671546503) (lf 10671546503)) (node (lf 8523341855) (lf 120954869743630) (lf 8523341855) (lf 8523341855)) (lf 136904835915977) (lf 3359063)) (node (node (lf 1297089473536049176) (lf 9371972920119112007752) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1695939) (lf 120958896275516) (lf 1695939) (lf 1695939)) (lf 9372026984762097385646) (lf 878300893853155356)) (node (node (lf 892973) (lf 1112497972765573188) (lf 892973) (lf 892973)) (lf 6376087635) (lf 16980599003) (lf 1144021519816441908))) (node (node (node (lf 40134926082057) (lf 7084387477402337886232) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622809) (lf 891794094777597966) (lf 16711622809) (lf 16711622809)) (lf 128108474425541) (lf 3178789)) (node (node (lf 10404369013426366930962) (lf 9371972902526925963304) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115624304824) (lf 120956211920916) (lf 106115624304824) (lf 106115624304824)) (lf 9150666052579047833768) (lf 3539301)) (node (node (lf 88253503491431971867082756) (lf 2023432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1958095) (lf 130855037943876) (lf 1958095) (lf 1958095)) (lf 2056419) (lf 1026927928028200990)) (node (node (lf 7449468943) (lf 15570722920) (lf 7449468943) (lf 7449468943)) (lf 68725987057749) (lf 139105067180253) (lf 1135014321366990912))) (node (node (node (lf 10403094675) (lf 6862945485923151052828) (lf 10403094675) (lf 10403094675)) (node (lf 68723570860085) (lf 846766893925957646) (lf 68723570860085) (lf 68723570860085)) (lf 8707908163813707907236) (lf 3309873)) (node (node (lf 10537361557) (lf 8486403089496225153070) (lf 10537361557) (lf 10537361557)) (node (lf 11953940559313576148996) (lf 120956614574106) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1639370194860933164) (lf 3309935)) (node (node (lf 8412526040113757855876) (lf 2023438) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14430134419) (lf 122060555403356) (lf 14430134419) (lf 14430134419)) (lf 7852433461) (lf 878300894926897196)) (node (node (lf 1482931) (lf 129754385612908) (lf 1482931) (lf 1482931)) (lf 1135030266232520860) (lf 1148555360443678942) (lf 1117009268907638868)))) (node (node (node (node (lf 1335429) (lf 1144040762276560998) (lf 1335429) (lf 1335429)) (node (lf 1515671) (lf 882795691481792520) (lf 1515671) (lf 1515671)) (lf 9371954918371161129118) (lf 3547567)) (node (node (lf 7822230220957683957892) (lf 9150620974244193681436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115557073053) (lf 107760730013710) (lf 106115557073053) (lf 106115557073053)) (lf 66527500755017) (lf 3227975)) (node (node (lf 122058542669978) (lf 9298167925027583557696) (lf 122058542669978) (lf 122058542669978)) (node (lf 57729259970569) (lf 127554355527716) (lf 57729259970569) (lf 57729259970569)) (lf 140203907735783) (lf 878294296514854936)) (node (node (lf 127554691580068) (lf 11006271524) (lf 127554691580068) (lf 127554691580068)) (lf 1098999269653250196) (lf 113643749955258445950943288) (lf 1116999921649516590))) (node (node (node (lf 1613957) (lf 6420223625954293252120) (lf 1613957) (lf 1613957)) (node (lf 8120639541) (lf 15972810760) (lf 8120639541) (lf 8120639541)) (lf 59930162520133) (lf 3227925)) (node (node (lf 1677893641) (lf 9150368779262130241576) (lf 1677893641) (lf 1677893641)) (node (lf 17114341567) (lf 7231817312605183361044) (lf 17114341567) (lf 17114341567)) (lf 132506789388457) (lf 3244381)) (node (node (lf 811043) (lf 9372081006510169096264) (lf 811043) (lf 811043)) (node (lf 1925315) (lf 130854501072956) (lf 1925315) (lf 1925315)) (lf 16175194345) (lf 1008913529384468508)) (node (node (lf 4094009381) (lf 1112516664463523908) (lf 4094009381) (lf 4094009381)) (lf 8255135771) (lf 17114816699) (lf 1026927929907249210))) (node (node (node (lf 9740205152083657170950) (lf 1080973871932833816) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 855787295844221082) (lf 1062930883167813646) (lf 855787295844221082) (lf 855787295844221082)) (lf 134706081112293) (lf 3309861)) (node (node (lf 981886983952629915) (lf 7379481350381815316524) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953567416) (lf 130851816718356) (lf 12953567416) (lf 12953567416)) (lf 909419) (lf 3457383)) (node (node (lf 125905424130211) (lf 130853897093128) (lf 125905424130211) (lf 125905424130211)) (node (lf 1695945) (lf 8560289157077627813956) (lf 1695945) (lf 1695945)) (lf 1859763) (lf 878300894658461736)) (node (node (lf 15973466287) (lf 15973376110) (lf 15973466287) (lf 15973466287)) (lf 12839492372788973043740) (lf 139104664527037) (lf 1008916280780783688))) (node (node (node (lf 29138736029715) (lf 9150341751067296202780) (lf 29138736029715) (lf 29138736029715)) (node (lf 68723839311925) (lf 990882084149297166) (lf 68723839311925) (lf 68723839311925)) (lf 1892455) (lf 3473717)) (node (node (lf 14832345243) (lf 8486529190285791756334) (lf 14832345243) (lf 14832345243)) (node (lf 1026930679425286276) (lf 130852219371546) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132507057873125) (lf 3473779)) (node (node (lf 11342766243) (lf 129754385448974) (lf 11342766243) (lf 11342766243)) (node (lf 12544308438262509879364) (lf 14764998748) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16712114357) (lf 954870334929666092)) (node (node (lf 1482805) (lf 84664140283912) (lf 1482805) (lf 1482805)) (lf 69825498701855) (lf 70927023841401) (lf 131955758227542))))) (node (node (node (node (node (lf 155653) (lf 1117015865977405536) (lf 155653) (lf 155653)) (node (lf 103916265447589) (lf 114696) (lf 103916265447589) (lf 103916265447589)) (lf 140202833862871) (lf 70927023611969)) (node (node (lf 83417800140907063963435012) (lf 7895990175650529263644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115557187765) (lf 891816085010481166) (lf 106115557187765) (lf 106115557187765)) (lf 131407277777095) (lf 3195197)) (node (node (lf 990895282651873428) (lf 8265006135112823734324) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 56629748359175) (lf 7231970443788607258660) (lf 56629748359175) (lf 56629748359175)) (lf 139104127590573) (lf 3408249)) (node (node (lf 15503581351) (lf 1112496870032703508) (lf 15503581351) (lf 15503581351)) (node (lf 121510330785941) (lf 129757942218856) (lf 121510330785941) (lf 121510330785941)) (lf 16443547829) (lf 1116999921515298860))) (node (node (node (lf 1597587) (lf 1144050657881211000) (lf 1597587) (lf 1597587)) (node (lf 1564839) (lf 1044938474622779400) (lf 1564839) (lf 1564839)) (lf 8657838173) (lf 3260681)) (node (node (lf 5838725143) (lf 7084324430306089467934) (lf 5838725143) (lf 5838725143)) (node (lf 139100905971869) (lf 14898937870) (lf 139100905971869) (lf 139100905971869)) (lf 57731139051561) (lf 3195211)) (node (node (lf 6509813785) (lf 9298276011418640646208) (lf 6509813785) (lf 6509813785)) (node (lf 15638012103) (lf 107764756545596) (lf 15638012103) (lf 15638012103)) (lf 131407411994799) (lf 1026927927625547800)) (node (node (lf 1342130966160048162) (lf 1071955128611618852) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 1108007568553951382) (lf 1121531563521933496) (lf 900827139937992756))) (node (node (node (lf 1006706695) (lf 7084333434206809341976) (lf 1006706695) (lf 1006706695)) (node (lf 12416622745) (lf 127551939608584) (lf 12416622745) (lf 12416622745)) (lf 59930162274341) (lf 3244315)) (node (node (lf 12349284500) (lf 8412616109902717845544) (lf 12349284500) (lf 12349284500)) (node (lf 17114325167) (lf 7231970434992514236436) (lf 17114325167) (lf 17114325167)) (lf 136905372803241) (lf 3277151)) (node (node (lf 1351717) (lf 9372081019704308629600) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 8191246189211708604484) (lf 7449731143) (lf 7449731143)) (lf 811091) (lf 1144021518205829148)) (node (node (lf 15906218149) (lf 1112516664597741638) (lf 15906218149) (lf 15906218149)) (lf 14967070931) (lf 70926889607277) (lf 954870336271843392))) (node (node (node (lf 1215997190170861574) (lf 1135039057694261272) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1548349) (lf 882790193923571726) (lf 1548349) (lf 1548349)) (lf 128108474179749) (lf 3244331)) (node (node (lf 4093878299) (lf 7084387488397454164012) (lf 4093878299) (lf 4093878299)) (node (lf 1614019) (lf 7231970438291049119770) (lf 1614019) (lf 1614019)) (lf 16040943843) (lf 3260781)) (node (node (lf 125905692598437) (lf 135800692178958) (lf 125905692598437) (lf 125905692598437)) (node (lf 1974473) (lf 129755660517446) (lf 1974473) (lf 1974473)) (lf 8121131109) (lf 1008913530189774888)) (node (node (lf 1369129474180087848) (lf 1071978769118249054) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 139103053766813) (lf 1139548161054572732) (lf 1135017070347386952)))) (node (node (node (node (lf 548871) (lf 131956697751652) (lf 548871) (lf 548871)) (node (lf 9002857885867424759956) (lf 130849265795080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 140202833862815) (lf 70926620958785)) (node (node (lf 83418980840616371656237060) (lf 7084360458003596869660) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916399665325) (lf 1071960072789655566) (lf 103916399665325) (lf 103916399665325)) (lf 9076870068535266394278) (lf 3195205)) (node (node (lf 2080563215) (lf 8265006138411358617658) (lf 2080563215) (lf 2080563215)) (node (lf 7896134315035445444742) (lf 8117450188125295378468) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1135037413930598572) (lf 3219847)) (node (node (lf 7046766629) (lf 81372451364884) (lf 7046766629) (lf 7046766629)) (node (lf 134705007206549) (lf 15838740588) (lf 134705007206549) (lf 134705007206549)) (lf 974951) (lf 900827139535339566))) (node (node (node (lf 2483101701) (lf 6420169582758764707864) (lf 2483101701) (lf 2483101701)) (node (lf 2023591) (lf 13288128520) (lf 2023591) (lf 2023591)) (lf 7181475939) (lf 3211535)) (node (node (lf 14429659287) (lf 9371846796239801221150) (lf 14429659287) (lf 14429659287)) (node (lf 9298010295745849426076) (lf 1048590) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136905372803303) (lf 3391829)) (node (node (lf 1297071879068287000) (lf 9371954905720602493000) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 876623) (lf 882808889648119868) (lf 876623) (lf 876623)) (lf 9372026984762366017710) (lf 1144021517937393688)) (node (node (lf 1417261) (lf 12617441340) (lf 1417261) (lf 1417261)) (lf 1794139) (lf 8389615675) (lf 131954483036212))) (node (node (node (lf 13355901063) (lf 1080959578281459736) (lf 13355901063) (lf 13355901063)) (node (lf 16711688377) (lf 738671705165299726) (lf 16711688377) (lf 16711688377)) (lf 107598678058756990325784612) (lf 3178785)) (node (node (lf 10404224882845128286226) (lf 8412724196293774934056) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8657575997) (lf 8707745989688981749780) (lf 8657575997) (lf 8657575997)) (lf 9150666052579048063144) (lf 3375461)) (node (node (lf 55528894308389) (lf 98417296834568) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731087) (lf 122058944790596) (lf 7449731087) (lf 7449731087)) (lf 2007251) (lf 878307491057238046)) (node (node (lf 385039) (lf 16577691740) (lf 385039) (lf 385039)) (lf 16846119067) (lf 68726792364093) (lf 1035935129564659776))) (node (node (node (lf 9961593105864873598982) (lf 6862900449926877265948) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 68723839311931) (lf 999883785980035086) (lf 68723839311931) (lf 68723839311931)) (lf 134705543946405) (lf 3178801)) (node (node (lf 4093878293) (lf 1080969475362652206) (lf 4093878293) (lf 4093878293)) (node (lf 1613893) (lf 8117450182627737239578) (lf 1613893) (lf 1613893)) (lf 68726792478821) (lf 3211631)) (node (node (lf 8412490009117514285188) (lf 108863664209934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430150867) (lf 8707908146763358076998) (lf 14430150867) (lf 14430150867)) (lf 8389566517) (lf 1116999921246863400)) (node (node (lf 167130062749736) (lf 135805256335464) (lf 167130062749736) (lf 167130062749736)) (lf 139103053717661) (lf 70927023726687) (lf 1026937276360065108)))) (node (node (node (node (lf 9518817198302440767492) (lf 131956831969382) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1515699) (lf 10334978056) (lf 1515699) (lf 1515699)) (lf 140202699514015) (lf 3252619)) (node (node (lf 7822122132367603810436) (lf 8486403079600620503068) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115557138605) (lf 1044942872669356046) (lf 106115557138605) (lf 106115557138605)) (lf 66527500755045) (lf 3342661)) (node (node (lf 122608365592731) (lf 9371846814931498893376) (lf 122608365592731) (lf 122608365592731)) (node (lf 57729259987013) (lf 891802894763343908) (lf 57729259987013) (lf 57729259987013)) (lf 13503516619794991923246) (lf 3383707)) (node (node (lf 128105521160357) (lf 12013748250) (lf 128105521160357) (lf 128105521160357)) (lf 1098999269653364884) (lf 2023655) (lf 1026927929101942830))) (node (node (node (lf 4630814725) (lf 7822122132363240767512) (lf 4630814725) (lf 4630814725)) (node (lf 4362543157) (lf 14898937864) (lf 4362543157) (lf 4362543157)) (lf 15772442787) (lf 3326223)) (node (node (lf 14429708439) (lf 8264925063722461151272) (lf 14429708439) (lf 14429708439)) (node (lf 12953575611) (lf 1071984262045827086) (lf 12953575611) (lf 12953575611)) (lf 136904835915945) (lf 3473751)) (node (node (lf 1297089473536032792) (lf 9150620998433449492552) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1794255) (lf 122058407919676) (lf 1794255) (lf 1794255)) (lf 9372022478413690945710) (lf 878304192388087836)) (node (node (lf 4094009381) (lf 13154803780) (lf 4094009381) (lf 4094009381)) (lf 8255168603) (lf 16980598971) (lf 878307492936286266))) (node (node (node (lf 9740061028098481635332) (lf 7822284261949826400280) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1531963) (lf 9932275726) (lf 1531963) (lf 1531963)) (lf 130307497681093) (lf 3195173)) (node (node (lf 10404369013426501148690) (lf 9150620980841263448104) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115624304824) (lf 122055723565076) (lf 106115624304824) (lf 106115624304824)) (lf 1925227) (lf 3359079)) (node (node (lf 88255274378863047984037892) (lf 127555362160648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966972615) (lf 13154385988) (lf 14966972615) (lf 14966972615)) (lf 2056403) (lf 131954482855966)) (node (node (lf 12752117926) (lf 16577790056) (lf 12752117926) (lf 12752117926)) (lf 68725718556701) (lf 139105067180221) (lf 1144021520621748288))) (node (node (node (lf 14161191059) (lf 7084306414808068325404) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 882795691481792526) (lf 68723570860061) (lf 68723570860061)) (lf 9003056068993060733092) (lf 3326257)) (node (node (lf 103914386186389) (lf 9150485876150976970798) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940565910645915652) (lf 122056126218266) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1639378441399517228) (lf 3482023)) (node (node (lf 3154452519) (lf 120958292295694) (lf 3154452519) (lf 3154452519)) (node (lf 8043744303020015894674) (lf 127558113624156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980582645) (lf 878304193461829676)) (node (node (lf 1532083) (lf 130853897240686) (lf 1532083) (lf 1532083)) (lf 1135028616763703452) (lf 1148555360443678910) (lf 1135023667417153620)))) (node (node (node (node (lf 1597573) (lf 136355549569144) (lf 1597573) (lf 1597573)) (node (lf 2023609) (lf 11006148616) (lf 2023609) (lf 2023609)) (lf 9371950412022486253726) (lf 3383707)) (node (node (lf 7822230220957885309060) (lf 7084306415907579953182) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 139101174472877) (lf 13288128526) (lf 139101174472877) (lf 139101174472877)) (lf 66527500754985) (lf 3293511)) (node (node (lf 122058542669974) (lf 9371954901322555981888) (lf 122058542669974) (lf 122058542669974)) (node (lf 1477237857281687620) (lf 129753378816036) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 132507192058031) (lf 878300893584719896)) (node (node (lf 127555698237606) (lf 12013830180) (lf 127555698237606) (lf 127555698237606)) (lf 1761367) (lf 13872496543863466164280) (lf 1135014320159031342))) (node (node (node (lf 11074183301) (lf 7379454317788934766616) (lf 11074183301) (lf 11074183301)) (node (lf 4362543129) (lf 1048584) (lf 4362543129) (lf 4362543129)) (lf 59930430971973) (lf 3277077)) (node (node (lf 3825410069) (lf 9371729708147047514152) (lf 3825410069) (lf 3825410069)) (node (lf 12819325103) (lf 84672327663636) (lf 12819325103) (lf 12819325103)) (lf 136904835899593) (lf 3277149)) (node (node (lf 11208532131) (lf 1117024664016584800) (lf 11208532131) (lf 11208532131)) (node (lf 1925339) (lf 12617515068) (lf 1925339) (lf 1925339)) (lf 16175177961) (lf 1026927927893983260)) (node (node (lf 7315234853) (lf 1071964475467087940) (lf 7315234853) (lf 7315234853)) (lf 14967087323) (lf 16846250171) (lf 131954483085370))) (node (node (node (lf 9740205152083657170948) (lf 9371846792941266337816) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1126004373065261234) (lf 1071938082556772366) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 130307766132933) (lf 3326245)) (node (node (lf 981886983818403986) (lf 7822203208151649861676) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953551032) (lf 9933160468) (lf 12953551032) (lf 12953551032)) (lf 1007723) (lf 3539303)) (node (node (lf 99517413499043) (lf 12013535240) (lf 99517413499043) (lf 99517413499043)) (node (lf 1843407) (lf 8781695121958818873412) (lf 1843407) (lf 1843407)) (lf 1728691) (lf 878304193193394216)) (node (node (lf 130854635823270) (lf 16577839214) (lf 130854635823270) (lf 130854635823270)) (lf 12839492374438441811996) (lf 139104664395965) (lf 1026930679290298440))) (node (node (node (lf 29139004497941) (lf 6641611578635998052380) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570810925) (lf 999889283538255886) (lf 68723570810925) (lf 68723570810925)) (lf 61029942616135) (lf 3506485)) (node (node (lf 121508719730843) (lf 9150611976940543574062) (lf 121508719730843) (lf 121508719730843)) (node (lf 1026937276495052932) (lf 10335813658) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 139104127639781) (lf 3506547)) (node (node (lf 11745435815) (lf 130853897093134) (lf 11745435815) (lf 11745435815)) (node (lf 12544200348022960848916) (lf 127558247841886) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16980549861) (lf 1008913530458210348)) (node (node (lf 33538661720085) (lf 90162369511432) (lf 33538661720085) (lf 33538661720085)) (lf 105784551419033653416149022) (lf 70927023841377) (lf 1135024766928781398))))) (node (node (node (node (node (lf 286725) (lf 1135030264486920288) (lf 286725) (lf 286725)) (node (lf 134702859460773) (lf 120952453185544) (lf 134702859460773) (lf 134702859460773)) (lf 123710025162911) (lf 70926889590881)) (node (node (lf 83418980732527781374738436) (lf 8412499009715336232988) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115557187757) (lf 12616957966) (lf 106115557187757) (lf 106115557187757)) (lf 131407143526599) (lf 3326269)) (node (node (lf 1302559) (lf 9298023803242437673012) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 7305757420083579682852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1135039063399416036) (lf 3449251)) (node (node (lf 15503515783) (lf 9932529684) (lf 15503515783) (lf 15503515783)) (node (lf 117112149942421) (lf 130857453863016) (lf 117112149942421) (lf 117112149942421)) (lf 16443416757) (lf 1135014320024813612))) (node (node (node (lf 1597603) (lf 1144052856904466556) (lf 1597603) (lf 1597603)) (node (lf 1564823) (lf 13153894408) (lf 1564823) (lf 1564823)) (lf 15101321437) (lf 3293449)) (node (node (lf 10268893331) (lf 8412499010814847860766) (lf 10268893331) (lf 10268893331)) (node (lf 139100905906333) (lf 15570108430) (lf 139100905906333) (lf 139100905906333)) (lf 66527500509225) (lf 3260747)) (node (node (lf 4362313753) (lf 9372081002112122585152) (lf 4362313753) (lf 4362313753)) (node (lf 15638012101) (lf 8117450201319434911804) (lf 15638012101) (lf 15638012101)) (lf 140203773485231) (lf 131954482806808)) (node (node (lf 1342130966965370924) (lf 98417297588260) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 1108003719927611542) (lf 136905708339384) (lf 954870335466537012))) (node (node (node (lf 4764803079) (lf 7379481339386699038744) (lf 4764803079) (lf 4764803079)) (node (lf 16711622837) (lf 129750962896904) (lf 16711622837) (lf 16711622837)) (lf 107598678076773038304280644) (lf 3277083)) (node (node (lf 32437673631771) (lf 8486403086197690269736) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 103364025614356) (lf 17114325151) (lf 17114325151)) (lf 132506789159081) (lf 3318163)) (node (node (lf 55528894275619) (lf 9150621013826612281444) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302181903) (lf 8560181070686570725444) (lf 5302181903) (lf 5302181903)) (lf 111830139851395718072385586) (lf 878294296917508126)) (node (node (lf 15906349229) (lf 1062958375723958342) (lf 15906349229) (lf 15906349229)) (lf 16846151899) (lf 70926889492573) (lf 963877535526600768))) (node (node (node (lf 1216014782356905990) (lf 6198817663272125448220) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 35738222026805) (lf 891797393312530446) (lf 35738222026805) (lf 35738222026805)) (lf 134706081079493) (lf 3260715)) (node (node (lf 6241361947) (lf 9371846803936382615596) (lf 6241361947) (lf 6241361947)) (node (lf 1630403) (lf 103364428267546) (lf 1630403) (lf 1630403)) (lf 16846282987) (lf 3309933)) (node (node (lf 125906229502117) (lf 103366105989134) (lf 125906229502117) (lf 125906229502117)) (node (lf 1974497) (lf 130855172161606) (lf 1974497) (lf 1974497)) (lf 8121131061) (lf 1026927928699289640)) (node (node (lf 167128854790184) (lf 1062977067421630568) (lf 167128854790184) (lf 167128854790184)) (lf 139103322218709) (lf 1139548160517701820) (lf 1144024269602144328)))) (node (node (node (node (lf 286739) (lf 1117018065000661092) (lf 286739) (lf 286739)) (node (lf 9002839869819446395028) (lf 8590049288) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 140202699612375) (lf 3187075)) (node (node (lf 117110136316053) (lf 7084387479601361141788) (lf 117110136316053) (lf 117110136316053)) (node (lf 139100906021045) (lf 13153894414) (lf 139100906021045) (lf 139100906021045)) (lf 9076843046387410583718) (lf 3227973)) (node (node (lf 4228112399) (lf 9298023806540972556346) (lf 4228112399) (lf 4228112399)) (node (lf 8486430125394151096454) (lf 8707745998485074772004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1135039063399366828) (lf 3375485)) (node (node (lf 57727112224777) (lf 846775146571595802) (lf 57727112224777) (lf 57727112224777)) (node (lf 134704470204565) (lf 15972958318) (lf 134704470204565) (lf 134704470204565)) (lf 974935) (lf 954870335063883822))) (node (node (node (lf 4630585349) (lf 6641530511643681980440) (lf 4630585349) (lf 4630585349)) (node (lf 2023575) (lf 1044943972181000200) (lf 2023575) (lf 2023575)) (lf 15504023779) (lf 3244303)) (node (node (lf 10671546515) (lf 6420241649148895789096) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 999920069864292366) (lf 4362592287) (lf 4362592287)) (lf 132506789404873) (lf 3473749)) (node (node (lf 1297089471254331416) (lf 8486529204579442917448) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 876635) (lf 108864268189756) (lf 876635) (lf 876635)) (lf 8855513644349823500462) (lf 878288799225069596)) (node (node (lf 368677) (lf 1044938479656304700) (lf 368677) (lf 368677)) (lf 6376104027) (lf 17114833147) (lf 1116999922052169780))) (node (node (node (lf 13356032135) (lf 9371729699350954491928) (lf 13356032135) (lf 13356032135)) (node (lf 12416524441) (lf 846758097832804366) (lf 12416524441) (lf 12416524441)) (lf 107598678076773038304034852) (lf 3211553)) (node (node (lf 10404368998033204142098) (lf 8486529186987256873000) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8657575997) (lf 108861583835156) (lf 8657575997) (lf 8657575997)) (lf 8855486620552901755048) (lf 3391845)) (node (node (lf 55528894341157) (lf 107764152565768) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695943) (lf 127556503011396) (lf 1695943) (lf 1695943)) (lf 2007219) (lf 900827138461597726)) (node (node (lf 909359) (lf 14899634270) (lf 909359) (lf 909359)) (lf 9224371956933029675162) (lf 114852675792889672658288700) (lf 131954483134528))) (node (node (node (lf 1812111379) (lf 7084261378811794538524) (lf 1812111379) (lf 1812111379)) (node (lf 33539064504365) (lf 1071941381091704846) (lf 33539064504365) (lf 33539064504365)) (lf 9003074085041039229124) (lf 3211569)) (node (node (lf 6241361941) (lf 8265042160611307880494) (lf 6241361941) (lf 6241361941)) (node (lf 55531042054213) (lf 108861986488346) (lf 55531042054213) (lf 55531042054213)) (lf 68726792429613) (lf 3244399)) (node (node (lf 8412526037914533249156) (lf 135802974158862) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698586323) (lf 1044943973791891526) (lf 14698586323) (lf 14698586323)) (lf 7852564565) (lf 1135014319756378152)) (node (node (lf 434227) (lf 1071986465699643500) (lf 434227) (lf 434227)) (lf 1135030266232520916) (lf 115457138711704186634616894) (lf 1035944475614822484)))) (node (node (node (node (lf 1106053) (lf 1117019164512288870) (lf 1106053) (lf 1106053)) (node (lf 1564857) (lf 990876586591076360) (lf 1564857) (lf 1564857)) (lf 9371954918371161194702) (lf 3318163)) (node (node (lf 7822230220957885309074) (lf 9150485866255372320796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115557138589) (lf 1062957271447273486) (lf 106115557138589) (lf 106115557138589)) (lf 57731273498697) (lf 3162439)) (node (node (lf 104464276209814) (lf 1080987068756918336) (lf 104464276209814) (lf 104464276209814)) (node (lf 40136939708425) (lf 120957285662756) (lf 40136939708425) (lf 40136939708425)) (lf 13503584176538449985582) (lf 3441023)) (node (node (lf 101166412513444) (lf 882803944261713956) (lf 101166412513444) (lf 101166412513444)) (lf 1098995421161226388) (lf 2023639) (lf 1035935128356700206))) (node (node (node (lf 1220741) (lf 1080949682676662296) (lf 1220741) (lf 1220741)) (node (lf 3825639465) (lf 15570108424) (lf 3825639465) (lf 3825639465)) (lf 8634112179769926238370) (lf 3178773)) (node (node (lf 14429642887) (lf 8412499016312405999656) (lf 14429642887) (lf 14429642887)) (node (lf 12953575599) (lf 127551939608590) (lf 12953575599) (lf 12953575599)) (lf 136905372803301) (lf 3178845)) (node (node (lf 1335331) (lf 9371981927318366765128) (lf 1335331) (lf 1335331)) (node (lf 1925327) (lf 127555966140476) (lf 1925327) (lf 1925327)) (lf 132507192107241) (lf 878307490923020316)) (node (node (lf 7315234853) (lf 16577495108) (lf 7315234853) (lf 7315234853)) (lf 6376087579) (lf 17114816747) (lf 900827140340645946))) (node (node (node (lf 9740205143286557491204) (lf 1080969473886257176) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094124059) (lf 990873288056143886) (lf 4094124059) (lf 4094124059)) (lf 130307497681061) (lf 3227941)) (node (node (lf 837756402579759250) (lf 6862972516317008347180) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115624304824) (lf 127553281785876) (lf 106115624304824) (lf 106115624304824)) (lf 7449976939) (lf 3408231)) (node (node (lf 88255274414894044227608580) (lf 135805256138760) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 16040714439) (lf 8560280149878373056580) (lf 16040714439) (lf 16040714439)) (lf 2056371) (lf 878296496611885096)) (node (node (lf 130854635823270) (lf 15839158380) (lf 130854635823270) (lf 130854635823270)) (lf 12839366271999406669852) (lf 139105067049149) (lf 954873085252239432))) (node (node (node (lf 14161240211) (lf 7379454319987958022172) (lf 14161240211) (lf 14161240211)) (node (lf 35738221977645) (lf 891802890870751246) (lf 35738221977645) (lf 35738221977645)) (lf 9003074083391570215076) (lf 3375413)) (node (node (lf 121506572230805) (lf 9371846805035894243374) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377215173) (lf 127553684439066) (lf 125908377215173) (lf 125908377215173)) (lf 13429788191944845590572) (lf 3359091)) (node (node (lf 6912548903) (lf 135804584968206) (lf 6912548903) (lf 6912548903)) (node (lf 1744981) (lf 129757136912476) (lf 1744981) (lf 1744981)) (lf 16712114405) (lf 878307491996762156)) (node (node (lf 1466531) (lf 135805658988654) (lf 1466531) (lf 1466531)) (lf 1135030266232471708) (lf 1148555360443547838) (lf 1144030866671910996)))) (node (node (node (node (lf 1204359) (lf 138554572824700) (lf 1204359) (lf 1204359)) (node (lf 1564851) (lf 990882084149297160) (lf 1564851) (lf 1564851)) (lf 1843297) (lf 3178761)) (node (node (lf 1237015) (lf 7379454321087469649950) (lf 1237015) (lf 1237015)) (node (lf 139101174472861) (lf 999907975236206606) (lf 139101174472861) (lf 139101174472861)) (lf 57731273269289) (lf 3342663)) (node (node (lf 2080612377) (lf 1117024661869101120) (lf 2080612377) (lf 2080612377)) (node (lf 1477237857281687560) (lf 130852890460196) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 140203907735759) (lf 878307490654584856)) (node (node (lf 127555698237604) (lf 11006828580) (lf 127555698237604) (lf 127555698237604)) (lf 52232641470535) (lf 136905708437736) (lf 1144021519413788718))) (node (node (node (lf 13221666949) (lf 6420241640352802766872) (lf 13221666949) (lf 13221666949)) (node (lf 8120639529) (lf 1044956066809085960) (lf 8120639529) (lf 8120639529)) (lf 59930430971941) (lf 3326229)) (node (node (lf 101165338640532) (lf 7084360464600666636328) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819325087) (lf 693635715065659412) (lf 12819325087) (lf 12819325087)) (lf 136904835899561) (lf 3293533)) (node (node (lf 15235063971) (lf 1144046261780856928) (lf 15235063971) (lf 15235063971)) (node (lf 128657491869890) (lf 8560280145480326545468) (lf 128657491869890) (lf 128657491869890)) (lf 132507124990184) (lf 131954482839580)) (node (node (lf 7315365933) (lf 1112519962998456388) (lf 7315365933) (lf 7315365933)) (lf 14832853203) (lf 16846119099) (lf 1135014320964337722))) (node (node (node (lf 1286277) (lf 8265096191712208519192) (lf 1286277) (lf 1286277)) (node (lf 9224227824150620029082) (lf 81372450553870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 130307766132901) (lf 3457321)) (node (node (lf 981886983952621714) (lf 8486285994806401679404) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1597507) (lf 990873290472652820) (lf 1597507) (lf 1597507)) (lf 16040960235) (lf 3178861)) (node (node (lf 125905692565667) (lf 98416222961678) (lf 125905692565667) (lf 125905692565667)) (node (lf 1974479) (lf 120959567364166) (lf 1974479) (lf 1974479)) (lf 9224480056518695862450) (lf 878307491728326696)) (node (node (lf 3154485289) (lf 1466496) (lf 3154485289) (lf 3154485289)) (lf 123709890978005) (lf 139104127525053) (lf 1035937878545055816))) (node (node (node (lf 46731190542357) (lf 7084333436405832597532) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570810909) (lf 1071946878649925646) (lf 68723570810909) (lf 68723570810909)) (lf 108203214782563847118798886) (lf 3522869)) (node (node (lf 12684861589) (lf 9150620984139798331438) (lf 12684861589) (lf 12684861589)) (node (lf 1630279) (lf 8560280126788628873242) (lf 1630279) (lf 1630279)) (lf 139104396091621) (lf 3539315)) (node (node (lf 15503532199) (lf 12013535246) (lf 15503532199) (lf 15503532199)) (node (lf 12544308438262509879316) (lf 129757271130206) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980549845) (lf 1026927928967725100)) (node (node (lf 93091568025198314593337380) (lf 103358119657480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 105785658228184424664121374) (lf 70927023841345) (lf 1026943873429831776))))) (node (node (node (node (node (lf 155655) (lf 1144037463741677664) (lf 155655) (lf 155655)) (node (lf 134702322458773) (lf 122052099031048) (lf 134702322458773) (lf 134702322458773)) (lf 140202833862863) (lf 70926889590849)) (node (node (lf 83418980840616371656237074) (lf 8486285986010308657180) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 106115557187741) (lf 990895278289027086) (lf 106115557187741) (lf 106115557187741)) (lf 131407143297191) (lf 3350935)) (node (node (lf 2080595983) (lf 9371846808334429126708) (lf 2080595983) (lf 2080595983)) (node (lf 98531217785703672605851654) (lf 103365099356196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1080994218402152620) (lf 3473785)) (node (node (lf 1384489) (lf 12013699092) (lf 1384489) (lf 1384489)) (node (lf 134705007206597) (lf 15570305128) (lf 134705007206597) (lf 134705007206597)) (lf 991351) (lf 878300895061114926))) (node (node (node (lf 873787397950718084) (lf 5829873772398985314328) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2023615) (lf 1044942872669356040) (lf 2023615) (lf 2023615)) (lf 15101313244) (lf 3326217)) (node (node (lf 10671562903) (lf 7084387480700872769566) (lf 10671562903) (lf 10671562903)) (node (lf 7084401006900703232156) (lf 15838576654) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 132506789404901) (lf 3293515)) (node (node (lf 6510092317) (lf 9371900862525073948744) (lf 6510092317) (lf 6510092317)) (node (lf 127556839325892) (lf 8560172059089269456956) (lf 127556839325892) (lf 127556839325892)) (lf 140203773255855) (lf 1116999920173121560)) (node (node (lf 1342130966965354530) (lf 12616958003) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1108007568553853078) (lf 8523849851) (lf 1026927929504596020))) (node (node (node (lf 2617368583) (lf 7822203197156533583896) (lf 2617368583) (lf 2617368583)) (node (lf 12953526441) (lf 130850474541064) (lf 12953526441) (lf 12953526441)) (lf 107598678076773038304280612) (lf 3293467)) (node (node (lf 32437673615379) (lf 9150485872852442087464) (lf 32437673615379) (lf 32437673615379)) (node (lf 1581121) (lf 107762072190996) (lf 1581121) (lf 1581121)) (lf 136904835670185) (lf 3342687)) (node (node (lf 29140078370853) (lf 1144050660901109880) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 8707755023276515573828) (lf 7449862223) (lf 7449862223)) (lf 2056437) (lf 878297595452440606)) (node (node (lf 129754989961380) (lf 135802974634054) (lf 129754989961380) (lf 129754989961380)) (lf 14967070875) (lf 70926889492541) (lf 1008913531800387648))) (node (node (node (lf 1216014783430647814) (lf 6420178592157042720796) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 35738222026797) (lf 10334978062) (lf 35738222026797) (lf 35738222026797)) (lf 134706081079461) (lf 3309867)) (node (node (lf 33537051025429) (lf 7379562416274619760686) (lf 33537051025429) (lf 33537051025429)) (node (lf 1728707) (lf 8560136011600552755226) (lf 1728707) (lf 1728707)) (lf 1126030764565946594) (lf 3342701)) (node (node (lf 6641602578041397330052) (lf 135802302988302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 131956429406408) (lf 13288603718) (lf 131956429406408) (lf 131956429406408)) (lf 8389566565) (lf 1035935127954047016)) (node (node (lf 167130062766124) (lf 1071984266676387944) (lf 167130062766124) (lf 167130062766124)) (lf 123709890928797) (lf 1139544861982818492) (lf 963886881576763476)))) (node (node (node (node (lf 548883) (lf 1135032463510175844) (lf 548883) (lf 548883)) (node (lf 9002857884217955877012) (lf 9932275720) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 140202699612319) (lf 3219847)) (node (node (lf 117110136348821) (lf 7822284264148849655836) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916399599773) (lf 990899676335603726) (lf 103916399599773) (lf 103916399599773)) (lf 9076870067985174806694) (lf 3260741)) (node (node (lf 6375596047) (lf 9371846811632964010042) (lf 6375596047) (lf 6375596047)) (node (lf 8486466157489704943750) (lf 108862657576996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1957999) (lf 3416479)) (node (node (lf 7046766601) (lf 882803943590625306) (lf 7046766601) (lf 7046766601)) (node (lf 1098999269653364932) (lf 1062970466929311836) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2040055) (lf 963877534318641198))) (node (node (node (lf 2483200005) (lf 6862891440528599253016) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361316282518) (lf 108860241657864) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15369789603) (lf 3260687)) (node (node (lf 14429642899) (lf 9297933724652820332584) (lf 14429642899) (lf 14429642899)) (node (lf 4228243487) (lf 1071977664975962126) (lf 4228243487) (lf 4228243487)) (lf 132506789404841) (lf 3490133)) (node (node (lf 1297089473536049180) (lf 9150611991234194735176) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1486246157188972610) (lf 8560181066288524214332) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 9372026984762365821102) (lf 878294296783290396)) (node (node (lf 499757) (lf 1071960077420576828) (lf 499757) (lf 499757)) (lf 6241869851) (lf 16980599019) (lf 1135014320561684532))) (node (node (node (lf 108862792450183) (lf 7084360455804573614104) (lf 108862792450183) (lf 108862792450183)) (node (lf 16711622825) (lf 882786895388639246) (lf 16711622825) (lf 16711622825)) (lf 130307766132963) (lf 3277089)) (node (node (lf 10404369013426501156891) (lf 9150611973642008690728) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1056833) (lf 891794098670321684) (lf 1056833) (lf 1056833)) (lf 9150634525732254580904) (lf 3457381)) (node (node (lf 55528894275589) (lf 1466376) (lf 55528894275589) (lf 55528894275589)) (node (lf 1827023) (lf 129755526299716) (lf 1827023) (lf 1827023)) (lf 2023603) (lf 954870333990141982)) (node (node (lf 7449468943) (lf 16577708126) (lf 7449468943) (lf 7449468943)) (lf 1810525) (lf 114852565098911132447113276) (lf 1116999922857476160))) (node (node (node (lf 5570256915) (lf 1080950782456741916) (lf 5570256915) (lf 5570256915)) (node (lf 33539064504349) (lf 84670985486350) (lf 33539064504349) (lf 33539064504349)) (lf 9003074085041039229092) (lf 3244337)) (node (node (lf 6241624093) (lf 8412616113201252728878) (lf 6241624093) (lf 6241624093)) (node (lf 11953868501719538221060) (lf 891797397205205018) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1639378441399517284) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 1466382) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698602707) (lf 1062958372301406278) (lf 14698602707) (lf 14698602707)) (lf 7852564533) (lf 1144021519011135528)) (node (node (lf 483379) (lf 1112519965682810988) (lf 483379) (lf 483379)) (lf 1008927827197329564) (lf 140203773386943) (lf 131955624009812)))) (node (node (node (node (lf 1204357) (lf 1135033563021803622) (lf 1204357) (lf 1204357)) (node (lf 1515687) (lf 84670985486344) (lf 1515687) (lf 1515687)) (lf 8265145767599913156766) (lf 3326211)) (node (node (lf 7822230218758660702340) (lf 9371846795140289593372) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 139101174472885) (lf 1071964470836232206) (lf 139101174472885) (lf 139101174472885)) (lf 57731273498665) (lf 3211591)) (node (node (lf 122056462254230) (lf 9150593972437638709312) (lf 122056462254230) (lf 122056462254230)) (node (lf 57729259986953) (lf 122056797306916) (lf 57729259986953) (lf 57729259986953)) (lf 140203907735787) (lf 878287699444989976)) (node (node (lf 1044936279962468516) (lf 1112496871106445348) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 9003002017000365523092) (lf 2039929) (lf 131954482987054))) (node (node (node (lf 1351813) (lf 7084261376612771282968) (lf 1351813) (lf 1351813)) (node (lf 3825639449) (lf 15838576648) (lf 3825639449) (lf 3825639449)) (lf 1876069) (lf 3195157)) (node (node (lf 1253401) (lf 1080959579355201576) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 129750962896910) (lf 12953575583) (lf 12953575583)) (lf 132506789388489) (lf 3195229)) (node (node (lf 303139) (lf 1144046260170244168) (lf 303139) (lf 303139)) (node (lf 1794243) (lf 129754989428796) (lf 1794243) (lf 1794243)) (lf 16175194349) (lf 954870333855924252)) (node (node (lf 7315365933) (lf 1044942877702815812) (lf 7315365933) (lf 7315365933)) (lf 6107586587) (lf 17114816731) (lf 954870335869190202))) (node (node (node (lf 9740205152082650513412) (lf 8265042148516679974936) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 138001394393243) (lf 1044916484389896206) (lf 138001394393243) (lf 138001394393243)) (lf 125909316706469) (lf 3260709)) (node (node (lf 981871590655615122) (lf 7084333445201925619756) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953567420) (lf 129752305074196) (lf 12953567420) (lf 12953567420)) (lf 893035) (lf 3424615)) (node (node (lf 95119098552483) (lf 129754385448968) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040845519) (lf 8707854102468317904964) (lf 16040845519) (lf 16040845519)) (lf 1859795) (lf 878297596123529256)) (node (node (lf 15973343398) (lf 16577822828) (lf 15973343398) (lf 15973343398)) (lf 12839492374438441861148) (lf 139104664527069) (lf 963880284506996808))) (node (node (node (lf 1220629) (lf 8486258964412544385052) (lf 1220629) (lf 1220629)) (node (lf 35738221977629) (lf 11006148622) (lf 35738221977629) (lf 35738221977629)) (lf 9003074085041038983332) (lf 3391797)) (node (node (lf 12684861595) (lf 1080980470479093806) (lf 12684861595) (lf 12684861595)) (node (lf 954873085387358340) (lf 129752707727386) (lf 954873085387358340) (lf 954873085387358340)) (lf 1639378441399468076) (lf 3391859)) (node (node (lf 6912598055) (lf 127555362160654) (lf 6912598055) (lf 6912598055)) (node (lf 51132995510293) (lf 130856648556636) (lf 51132995510293) (lf 51132995510293)) (lf 16712114389) (lf 900827139401121836)) (node (node (lf 1466515) (lf 81365202747400) (lf 1466515) (lf 1466515)) (lf 1826911) (lf 1148553160883421374) (lf 1026938375871692886)))) (node (node (node (node (lf 1335431) (lf 139654084452478) (lf 1335431) (lf 1335431)) (node (lf 1466535) (lf 90168543707144) (lf 1466535) (lf 1466535)) (lf 6510338141) (lf 3211529)) (node (node (lf 2080579607) (lf 1080956280149180446) (lf 2080579607) (lf 2080579607)) (node (lf 103915996946589) (lf 108860241657870) (lf 103915996946589) (lf 103915996946589)) (lf 66527500738633) (lf 3408201)) (node (node (lf 4362330141) (lf 1135039060378615872) (lf 4362330141) (lf 4362330141)) (node (lf 13490512069) (lf 11006902308) (lf 13490512069) (lf 13490512069)) (lf 140203907735727) (lf 900827138058944536)) (node (node (lf 3959808045) (lf 16577232932) (lf 3959808045) (lf 3959808045)) (lf 12618104422856248672278) (lf 1121531563521933496) (lf 878304193998700596))) (node (node (node (lf 13221798021) (lf 7084324427007554584600) (lf 13221798021) (lf 13221798021)) (node (lf 8120639513) (lf 120954869743624) (lf 8120639513) (lf 8120639513)) (lf 57731139018789) (lf 3162395)) (node (node (lf 10268885140) (lf 7084387486198430908456) (lf 10268885140) (lf 10268885140)) (node (lf 17114325179) (lf 7231862348601457147924) (lf 17114325179) (lf 17114325179)) (lf 128108474212521) (lf 3342685)) (node (node (lf 15235080355) (lf 9298276029010826690656) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 108864805060676) (lf 1695823) (lf 1695823)) (lf 958563) (lf 1116999920441557020)) (node (node (lf 12684992677) (lf 107764153057348) (lf 12684992677) (lf 12684992677)) (lf 16846135515) (lf 9372081034554964132026) (lf 1144021520219095098))) (node (node (node (lf 1417373) (lf 1080980469002698776) (lf 1417373) (lf 1417373)) (node (lf 1126003273486450842) (lf 738675003700232206) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 134705812644037) (lf 3162411)) (node (node (lf 1286173) (lf 1080959579623637036) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 1062930884510711828) (lf 565315) (lf 565315)) (lf 15906726115) (lf 3195245)) (node (node (lf 99517413531813) (lf 98416625664014) (lf 99517413531813) (lf 99517413531813)) (node (lf 16175079625) (lf 122059079008326) (lf 16175079625) (lf 16175079625)) (lf 2007157) (lf 900827139132686376)) (node (node (lf 4362461229) (lf 2023552) (lf 4362461229) (lf 4362461229)) (lf 139103322218715) (lf 1139548161054703836) (lf 131954818703432))) (node (node (node (lf 46732801155093) (lf 7379481341585722294300) (lf 46732801155093) (lf 46732801155093)) (node (lf 95507501207548606221221916) (lf 90168543707150) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 108203214755541699262988326) (lf 3359031)) (node (node (lf 14832345237) (lf 8264979113515059462196) (lf 14832345237) (lf 14832345237)) (node (lf 56630151028807) (lf 8707854079378573721626) (lf 56630151028807) (lf 56630151028807)) (lf 132507057823917) (lf 3252619)) (node (node (lf 11745419427) (lf 16576937998) (lf 11745419427) (lf 11745419427)) (node (lf 12544308438262509764628) (lf 130856782774366) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16980549813) (lf 1035935128222482476)) (node (node (lf 93091568025198314593337364) (lf 107756703039496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 123710025195735) (lf 70927023808609) (lf 1035951072684589152))))))
set_option maxRecDepth 524288 in
private def p20733 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16b42f941d783ae088c0ec4873810a1a3c31dc6ef0c7521c61b583948bcf0f0406b45e58bce151c2f2469790e622f413788be8d1b07cc2d9825e88ef163c2ba842e88e307cc12c44318b260604218848a85b7151c2a98392818711c42a48476817f030c10c80be85af0b6c10a82d68ccf16042364661857217d232ac6e10dfe1a3230ac22305a5183e12585a48c1b00e417c430d85ca0c322d1c58f0733093c2d243918722152c1cc419d815603020ccc199042e0672217c24f0b450236046839482af09442d2413f8aea167209dc317177504d6384865e804304fc5c581b1027604d426b80210392068c32f860d0c3a19ac3448a3b085e2d9c3078b87064a2d4c016804502760c440ab80548c1f28ec09f8b8b0362063c0f2442f827e2e2c09d8311063e0c8c5a98b8702f30b7c21d802d05e10086010813f171606c409d83631556072c46f4157827e2e2c26b81b1026a2e04555862b0396183c33081a2804305e409d8311004200640ad815706460c945b38b5314760b8402286150c1a10ba30ac13f1716135c0d881350c2910be016861d0d120bbc1ba8055016e025c32a4157885e055a309c43b09e1055e51d8b8702f20094010801f02ae063c30988b68cab02e456d46518dde1aea0bcc135027e2e2c0d884d7163e05e430686158cbe068c309c1cb155510be1b1813a82f304fc5c5813b06221944344817916a605fe16f844300660bc20bcc13f171606c409d8135064a28ec5c3802b087a06340a9413f8276009400c89dd13be04fc18f83250c262e3429b835109ba05e40bf85490aa210bc17d85070a0a0f840e285e282ff13740bf80250032050424684690a520bec28285b70afa0db42ae417f830205fc2964613827604fc18f8b67068628ec022831105c20c945c3847b060e1a5c3078661026a2e745dc44338056063402b42078c2a199a0bcc02506a2137419e413f827e04d40128b9d02f20cf419f8351069a2e345b38aab0092074426c8bc482f3081c58f89dd086613740a08b8d02f205fc30981cd1476062445b413f840e2c7c4ee89df06660cec5e583bd077e184c09f8505085e05042ae818102f205fc22c852d170e2e340c581cd116d04fe1e08afb077e0ef458f89dd13be175c2ee83e30aba2cec09f825f147609540c482c901c621c444682470329184e29d8b870a6e2e341038b1f16a604d45ce8bb50caa2ee4309866297972d4c1038b1f00660b7c09d8311026a2e745e5853b170e10fc5da8bc905e12f2e5ce8b5306760ccc1038b1f00660b7c09d8311026a27745e58505086e10bc17881410d1206040bf860d0a5a197c5dc8b8c97972d4c1038b1f00660b7c09d8311179610dc217857b08e60bc4191868b16ce28ec307861f17792f2e2d8833b06662c7c4ee8507038a178c2a48573028206040bc817f099614b45c38b8d087e062c0e688b497931a4432cc6c50cb12f1e1e1855c840f081c5a94ba98a6e1374283420782760c4409a8019173a070c030836314762aac016804303962ea4306861d00ae01540c3818f01722e1c56d845d01fe03f4283850d02e2138410385e2978b019c0ac81a297871c2c3304bb380922eb60e7806697332e8432848af80ce05665cc86608277009400f89dd0276050c5d98b53175a10bc0ac834d115e0c320acc15914752f061e3833c82b32d9c5e0860f0c3e011409d802b0312015c18b8159170d2e060228021155602e41a2806515b60414087810717022bec1e380f101ad05665d98b53175a116c5c5842f086e006401282f70b0204ec0a189dd13be05040ac82170b412f0609d802b17662d4c5d68437173a04d4329818902a52ece09d8a3b15562ecc5b38bbd068a1874306862903962e8a5d9c13b0286009400f89dd17652efe29d850697670d345d9830c977b00cc0c483151777011402b4bb989b207340d14bb78ae616825dac033031610fc0a94bb3886222be0c081408d2b093c0ca44d184920b620aec7090d29056609d8143173a04d44ee84d7028206040bc84d10a7213c45c686dd039a183432f81a282772e7409a8019163e04ec21b815902ba018451d8aab0086072c5d4860d0d121b744578bb516a60b7c1788319170e11745d94bb5886e11a45d9cb8b1763135c27848af805a00a45a98adb08d6118c23480fd01fe2e1c5c58b3b0bce2de40c785cb115d2ebe10886750e2619fa5d2c31516cd04ee09d8aaa8a4702e4096413b974a04ec5c584d7173a148a5d6c02500320be2291c351026a0094010801f00320be45a98a3b0396010c0d186610c1e18ac0338063068a0d24082810716ce2e0457d830d09060f1c06b8b87067a017c18c852311b12e9609d8b8b09ae2e7409a8b8d15560d2c0e881a30cc2183c3158067008628ea5d1c04900cd04ee00c802505f22d4c09d8b9d026a070c51d8aab0396010c5d284dd17462e34330834b0c1e2eae315806697270b142d68b929753197c3148ba780ce0cac0d14ba58a0e14dc29d8b8d03ae2e1c0e7831911b12e8e26984dd034607445c64ba18e1218a25cec1ab0032018451d8aab00862e725cfc7090c7d2e7606f81af03962cec08080fd01ee2de456d8afb075e01b408380cd00c62e6e3208b998e1618aa5cbc6ff0ca92e561b4839e9727164420585f484c30afc130425d857e16e412e4b9181560e8a0b0c42908f9055e0ab8161004d) (ReplayFast.packedGroup 6 0x2e840324c878c8a18bc0324c858b8a13da614cc2918cd320e09b81a29903155c23a4c7f89060c225e0c357178131f62c0846e98f717142794bab83962eac008cbc309ae072c35180110345004e00986a898f331a417841658126160c0b28243116d22be0e588af172919a60d186690d5131de0218bac98eb07440d14c73875a1aa2638c3af019d31be1c2855c98db00f417d4c6b88ae11ac2ae4c6786ee0bca630c47b060d1a6e28986c50d35310e03880d6986300f41c482fa984f010c0324c1986aa0c2a5e5c04300cd2e5626b81cb03490afe2dc82bf04b51c3e0e78ba28e17001c032470989aa073c28a46ff89060c32035c00900d51bf60f98c308df7038461346f98aca2f2a379c0ef188519fe2c5867e811b161404641618b16058223fc58b08fd11f62c5847c85df0b7c17742f385be0bca178c2df05e10e7e2c6839e8d9316345ca45998b0e16622cdc5870b3517b62c485ec860f0b8418341fd83da07f2100c1ed04010c1617083048d0f07cc60c40138d0e004a342c6870d0919a634386688cb71a1c32d46498d0e192231ec6870c7918ce34386328d471c2c35146538e16194a357c6c90d5d1b3e37986ce8d431bcc35046f78e1e1bda366c70f0d99184637f86108d331bfc34c46e98e121ba2360c7090d81151637e85448d4f1bec2a246a58df21512197c6a5065d1a8e351832e8c2f1a9c19740138c2e004a308c6110025302616f8319087600b46304ba3868a2e8a5fbc58f17ed05f62c9817c97c3164c5f045f586e217d20ecc59103b11c4e2c987128cc3164433041578b1e055a09fc58f027d183e2c7860e82f30c640bc430f85ca0c3a184c2e5061117c62c885f084bf07cc12f45f38b2217ca1b9c2e706e5167e2c7859e8b3b163c2ce45f78b2217da105c1f1041512362c9848c891f164c24744898b261222245c59309150c2e172830a886b0ba421a42fb85c60bea17cc2e305f105060fa8140972316545c843a98b2a0ea21d1c59507450e9e2ca83a697ff0b8c633454f8a9e3022377c2e317fd11de25e84768c1b0b8c30646c38dde1b0a634c68b0c3d319e01f838708d60bea62dc35506791bc61df8c5a8d8b1b143784c6588a2117c2ae4c638bd61452630c2f118bf195427846278d0e189a332c57b0bc105c62e583d682d30ca4332401982e200640b44c5d86da0f3262dc3bd0ab9316610386468c831c2c3204c57848e0b4262ac3d7178b04cc35bcbc50d6d0bde17182f698a7058c0cc4c5185ce0cf2627c2e3007e0be2595c2cf16752c9659285c5165509760f9825c989b1f1c3e985ff0f9d1aee35d86ef0d1d312e1dd83ee989316dc1044c478b9613ca622c21503a930c660c83f0817b092461880bc98870ca42e48c4188460f5a61fc5c70b962ac25fac41505822fd261ec55d183e0ba419e4c3b8c9e04aa61cc21703a918fe31f80850e1218d261bc0b915b130d616481e68ce71a1c3394c3386d6157238ac18f02751bde37b85448dbf00d4078807101311a065cf86808c6f1b7c385871480b71c2c31b405980b6000402c4c31844a0b42310c6210dfe19ba263c6130876131a616c2e3185a0fb2617c3870702307a616c38707023082615c53906cd18e637f8638985318fc384868884b707cc12d4c2781722fb4612c12b184718fc384864a98430cf460fc4e509c61572471c8e300be2232608c2c9025d199660882550cca19140674c1d80460cf260dc0b7012530662d9825a982f0ba42ae4c158396079a341c70b0d05304e0fc815498230cac60846dd826a1b725f6c32917d9193e377864e8e2b19b40f3465f8cbe1c2433547058e161ada36bc6d70e0a1c521d2c5950749304612a81a4981f15f42f045e780e2179a606c2cf03cd302e2ca85910829302610f8559091519163778644980f074c2994c05887a2c22601c1f703ea009a372c6c50dca13ca600c007019919c6362867097ff00f41c482f68cff05d40b0451d8d8a1b9228bc51d0a2e0cf22fac0af074509662c882bf0cfd08262c885f482b707cc145820b0412096401d815b00e2009a314c6290e121872354c6a9065d16862c785a08733163c1cc4bfd8dfe18822d2c58f049613042d24bfb8b1e16925fcc70b0dbd2ede2c78bb697ef09445db4bf581660452217c4c3085d2fce10c8215022910be2c7842e97e30ed408880cc97df089416c4bed80da03325f5c62b0d171c2c34544c78caa0bc21ccc4c707312fa6114811497cf1a6437f862c97cb01fc0ff4be38582074a5ddc4b917752f86257817d82fa12325e9c2b517a52f7e227855c97bb04640ff4b818b1e093c5c04bdb8b22100c2fa822507512f662c78b8097af15ec27e85de97ab0adc16c4bd382f6074a5e5c58704722f2a5e8c58f049e15cc261859e85870b0c296467d848e0ae416946198c3219f20ffc1ed03fd1aae38786aa979f07c414b82410afe082a32ec6f30cb9083e0f8820e979b08f42c381ed0aca051c5e5c59b03fa046633b8702822f045c1128118978b1c2c3264bbb8af613f42368bb58aa2177a5cec57f0bc51b6615c82d88d671acc37986d88deb163c2bc82450b3d186e30d86f50a891c4e216848c8cef1c3c33b467f8b7217d2108c61b0cfe0842369c7130da52e062b9859e84c307cc13048bd83e616442dc855c916f07c4104420d83e20832130c5b904c11ac638986b083b3)) (q (ReplayFast.packedGroup 6 0x792648c3390a6532260df80608a4703b4291492d89b224b2126c24d032910c621880668a2b0ce4013405599120152218c6310d8a145200fc01f08620c3234dc3430d360c1a600c42d09110ca6363863300c904ee0228317027632446304063820e04bc326864b0c822e840348063065230026c4c0ef1821119e0e5806688ab119c22a855c9aef05d4214847e9abb0a6c2f24cbb821e35da60ec3cb04ae307264dc3451ab92fb61918367080631fa322c4d71811185e22e81c319350cbe0248ba102ba32ec033420789ae06dc12a832f0c2e191410380d1001a2fb2066c3af01ca03320b8c0ef083e0eb40b84d5d82ba2e84024830500ca0e6c6ae4307808a0c1a6c3c107191d361622e850c8a830c7c17b437f8afa0e4a1bdc37f0a820dea62dc34d069e0ea2480c03905f5223e022831500a90df61b4837c909f0b3c447884f00fa01ec480484f909e20c2429c2e518b520b605c81fb1059213e427808110a531fe1aa8c7e815702ac1d24225844a085406041c782da071a60ac6711829307660e80da911f20c4445807f111d360e0888c269b0317742ed846c9aff0f942be85de9afb102c16285f69af704040304d7998d600fc17d4d778086322402b40a9969e2d8c18a8a36814b02a40528026991b07c40fb8c8c9aeb00b4015899482ab062c0fd8154889f113c3784c6998d204ea6b9c0af004d35c602180628b3315942cc4d6f8c42078a6b6c5930b2214a26b5c04300ad35a6025830c807700ec0484d67866e08840278c029acb10ec21e89949ac7079c69d8ba29ac3331c5f8cb9b17e1120624086f09abf2c645c18b4d146a31e45b04d5d820a105a385c70b019933de16481e2991f06c40e581e70cda19ac5e18ba1191e068a645c0e119ed0c1602483048d7f0ebc64543d98d760f62342c6850d7d192632486be9ab70bbc35d83d497db135c0d346358172038403680850c6a2e845cf8bec9267059c0b584b50de916c61e380d88b5f16bc2d8833c925f005400f816e925b07340d248c78aca166a11dc569047609e45f248c58a3217da461c92d118e231424988c2925b24bc250849b125924be4998497125d356626e85089aaf16b41044d558a760d9a698c111076a34c40324c4387760d5c19e4c1b97fa306a32ec65d0cf10af615e8c429aa7334c06b4d518676141a6a7c33b07dd353601a80ff00c1333e0148cce9a970e346374d49878e351e0788c429a8b0f0406d4c89991218726a1c58f0995330628685070b5e33025e7cbcf0031137e27084df070e0e042ae44f1836a13c26a0c10700c913c626b843d09e234fc32dc65b0dcd34fe09b81529a7b0ebc3514d3b974219aa69cc1cb174204d45d68009034534761728d1c898f0b7c2634d37878e046a69ac2070c62018a457c1b1068a22ba699c4dd0a5d34c631986a897d700b41a28315184e2fac178416580720592697c1531a5b002402b4c79862a00b463c4d2b84b616ec19e4d29886e1832693cbc902a53496313805698f32ef42218c789a2b19045e18d150199348e1e283c308a50bce019844305e53486024834500c9306e01682ef00aa0dd460d4d1f97f219320b2c0710dbe05940304d1d86aa308268dc1cf00d1068e26b81b1034534660e58d1789ae068a668c0db19a2035a68ac00d03452eb61a58bac9a270ddc65586bb192d343e2e2842307b5166611c85988d1f1a3c349863b0c4e343c0424d1187e20fbc2be85af0ab9343e00380549a1b0dd41774ce780da339a685c0430062333c6348caa9a13046c15ec2bd01b532ae0188caa9a0f043c20f8cdc9a0b0f2c1e4845388a611942ae4d03808a00a418b8c611922333a680c651065d33fe3158bf919e133f664b8cd70c661afa67dc51319f31b143184bed80862fb267bc0290086333c30f861d0c822e845f64cf5820e309a679c44319e10e9e05983a699e313542784cef8af611ba31ec63d0d7d33b617687c886e30dc41d24c97883e325a675c0f519d301c406d4373867a036c2dd825a80e701cc1d0837299cf04241da80cc99cb13640d14c6186863182353c6af0d4d330e661833c8d5b1b3c356412d875e041c0668c230259338e1d78107190e0332670cc1f1781337e0ac806899930b946644cdd99ae04b466dc64f0c5d335e1a48cd697db041c5f6806499b301b40424cd7821e019266ac4dd1781334e1f980db19a30af43434ccf81720152666c30717ce019237fc3550dfd18460e58137174d01e609b81ad02a201e430844cd89061332665c1c3006e0182664c4dd18b532d62bc8cb4998f0d240888068998b02442c2809299871384660c4df0ab932fe04880930b0a22da65ec583041d32ee18381c908f214b263ac4d9026e31d2609c37505da304c04a409b8136054265cc2e3067932de63b862900a532d612285a0996701cc1b94cb188d2313a04dc1f9012b026c00b809489f7114c23282f50de20fcc27d833c98a30f242ae45d18bae17443788c510ab932be1bb8084995b00241834cab86ee0bba654c36f081a0e8a653c5c10a09329601f846905f52f7e22c8bde994710b424546a5888e1b3c3524ca183962e8a64fc3350a0d32761b583a298ef0d2c63b4c9b89ba14d42834c99875e034264bc3ad07a9325621f831905e1324e2be85e29923057430e4c299852322a647c00900c5323601a8098991701b407480cc9913) (ReplayFast.packedGroup 6 0x22364488271111903ee07d88fe9217084c11080c0921303040484903838a018247fc3c11bb909ae0f981f1120609ac4888265121109ae0f981f104d609e447f490383e607c4481890b04e2246222cc5830ab9113e22c844e9c530dd46eb4599808a166268bc02b1a2d03ce03880f29c4f0ebc0728c409a2f063409d4cad8afe083a376c4d50686144c37586ed17861a646568d169c4b1dc40a5877c9c47154c2f04083805e03ac0fd80829c2306d469f4dd9806606d47084cbf85d20ce42848dd90a0d27be19683fc93db029c65f422f93da27bc1174d8d82962c622eac4050745069e2ea8d8c819f032c067800d065a069a667c043199d388669b80da9c3f0ddc5ba4c9b869e109464d4e1d883a355270dc34900a9312e2128c4a819b041c0664e19996a16842ba816c9c2f0ae42974e1583e207d40b34e13976e16842bb83f296db2db45218313145d2db618c8b6c9c23110c66986631a7d37ee2e38dfa9c1f28cc18a8b5e96db0c545b64ba5974a28ea706c31916e5382e2e28dfa9c131bd40b6495392aa254c1174055808601526f7c5910a553786221843b1631133619184cc99370eec64d4d2d996a05b2620c5c51881215e42c836510ad31a607a8dee8e1b34b41d1409b8012026a343c41f0e19184e26a861285130acc144868682670b3c0994c2985d204f4013413188420b3c098492d875e30a235fc255125919260168179031e31a2074c0e90c921afa6efc4d50a2534b61b5809281d30ebc1bb80e907a9349e21f81ad1bc1195615a82d289eb195427a424381c6090c6118dc0984b04246128ce6995700b40bf8443037606243498d270c4e34b2347c02d017232ac1bb80ed0d1d33a63388ce88bef0ae42fb46858d0a0a022ddc5bb04bd0c3e243830e848709546ef419d8bea026404982430339381e09e843487f70e6c1fd4e0589ae06c42794e03859233a2700c1cd01a137fe12a80e3111937f607e8c888d4f0da4353837c9bf713542794df981fe0fca674c1cd035e079a62fc0f119d119fe37b86d50cfd1a4626a8c5e8a3b14743484df7853e05b208cc2790231317e01984430376317a6fac101160d37ce0f881f502d937b60f881f50a9a1564236816c81e703cc06d4c35837a30d26e0c1091821334e26b81b5190503460d780d09823038c608451d8a3a2ec2657c0e5005a02e40368cae988f06f46234bb183622ec2642c2cf1bda3212323c1330d6e0f6a321c0b919ce191c321865917fa3702150c6df01e20f046a682a119a5173622085cc9be303e46f7c3c107e51b760e681b10db918fe05c8ce701c201b431f4c59835e038c12a892d18b2377a1fdc109076a0fea6f6c1eb1bd72fe4336420781c6081a068c2c901c609540f380d10cd537a616788ea992f03b41bb8c9699cb03e406cc3c101b11b7667286dd19e53446688833c9bcf03c46de417181de107c0b886b7182133ae1e08cea9bcb0b340974de383e207d40b74de1826e349a672c13719c9377e1da8109019d37760fb81f301b531461e58c509bb7006c01281669a87151c2a8847298c7164c6a14347868e318a6ecc57b08e5349e0198d2697db0d345f64155805e0552698c3491a61338e0728ce2985300c4614412d81ca04b2008c1b1002118460d6861099bf074466f4cbb869232ea0b2c165120122be02488ae860b0d14182411984720462322c1b10c8918d601486349acf087c6b34c95805632525cac1b11729319e0188c668df307b437c4db1847236c26bbc4971aed231e11c88c68cff125c33f4c5f98be0bc245bc297116d375e01c82f68beb16542fa4dd5814e046a6e9c2b503b50b0e16185289ba300e40304d138172020a2f3c0f50bcd33ce0dd8cf297cf03b468946fd884a1bf25d9c049068a2f9c5d94dcf88ba05aa6e6c2510b41198e5cb866287bf0f7c19e4dcb8086335a386c3ad07ad173630d870d0b99305e1738c169b930c646e44c2b86a230aa6e4c18f18c205e2669c0ff00e20f046698d4699cf03846734dc78386142a66cc0b901c23362278c02b09e137162bb859c9b870cbc30e4dc180a600240a94c2185c60e041ee8c2088c70c942318c4e89e30634278408f811e00626dfc32508b60be2693cd2705e134960c481ad008600ac3088056860b0c541824329821e0d2420f83ad065101961a4806499bb00d403046118c3a2e8430f8bc30c212e9e0e58ba698c334943494599862e3182298c10f19b914ae29883350a5504666d881190b3136f603880d48a4f1494293833c9b7715bc0ff4db9829a07f26dbc2b305b10aee15d81d29b6b15ac0ff4db38986168a6d8c56503f922de120857f116d36be1258bb68bdb169c2f64dad857614ba5cfc0e500c5069633b81fc81a304d45cf81a503420cb400680d099bf0d2c66f8c7488630d2c2184dab821e2bca6d4c3230dfd369e15b82d4841709141054da5848a15e445b432f868a0cba150c2a107e5368e09b81509b43041c0848aa28bbb17742844d9f85ca0b9c0554be797ce3182194c32907f51b1e31986c69b3b0a6416b4d9b80d2366669d81e69b2f04046444d9581f201826c9c137177136362ed855c84070eec1a78d8c8327080c0c981669b1b109420c46fb98ee073c6c640e781ce041c16480b90df5360e1a48d829b23072c6c7c4671b1b34ec0f24c89806e322237dc6fb0256336c6134d8b8396))) (q (q (ReplayFast.packedGroup 6 0x12e426184c50a7606540f88119069a0c344978041043a15542f98187042613dc1b281bf05a625f44bc85550a9a17844b282cb0b8e09ac49285ff124513de0e7834b1b1d04660c3853b01aa1244261819509ee135410f821d03b60884027897b0286061c10e821303e207943368bf909e600dc60182d90f321e1c08c8788832b087c109819489ef25e427b89c4895f12bc2a748b58a0217e43e8488d8886196a34bc4370c6d13de0248345039e363a06ac5370a72153410f821301aa3a744f2819b0b3e063c27b89a10a9a156423789e50056063c10f821d03a625e40e58e33116a127c45c44f793e2087c10e821303ea07c401b8167037e074c4bc81cb05a62cdc16588b081ab084c10f8539033615642a6859f09ee0d941b180d51be611bc251860d0a32359446888cb119e17fc4ad8645137d0356109821d05b2087c0cd85550a9a07d40f981f1028600dc31b81671bda017c0df85e101aa256c59d818f05921a5a06ac22103ee07cc10e80d503e20b3c4b385c7111a2434137890492cf15542ad89671b0e2632460c31f0c1913de29c89e90426087c0cd821d03ea07c41b1897705b20b3c46080370c6e059c21b81bf039613dc4d648c18ab215346f9846f163223043068443136d3a860e58bb11bd60792641cbc319053a7e24c880c9d3b14dc4ab4df39c8a087c10e82130442254c0c5894a8c6f00dc6f944f78b8e0b2c31b84f699a7072c6698ca08823104416280b30412154c1d4409f855e027c1084cc388ca330a74dc52d0be53a6664886d90a7a0d442994e218b7e305a079c3c701e5324615a82d8847b08f4252859a967b0bdc23945a989ae16a22a1c0e501da2ae21bcc7070e061b3c355844b0a860de2592c1b116192bfe11382d895fb351c16c4ae786ee2aea4a2c3390a1521e61988c9090eb21d443c48d391a603bc59b48d3966e038c57f48cd801219a2187c04d06aa0c3a44cc33707dd22560728a608b9317245928b368b9317242e38b569127224c57380e51679224e07780e315f921de15b811490eb21d424c84a510ed21d643a849b1125045606a811490f3225443c849d1131230e74c881a8947230c46684950946127c46948cd919a126424e88ce919b2334252894481ab388406a4e9989421da274bc2b305a138a61888e289d2b147c0ea4ca386120c2c21681850aba328c1e584e510a537e61dd82e301fe30c41c481a91bf216bc3324e9380860ca2748c6331b95386e0878e1a9d1f0b0c6ab4e8d8b3a04fc2b9850491db239c476860311e93a2e0878d1a9d1314dc1b34dab863e28aa6d0cda11b56299a743c02b00a528f60c5818914792d56221843d16a930166028b4c9d0b0e3448043a7880a0e9a2abc5570aa20f32741c5470aa211d2740c5570a920e3a6e4c2e5069a0cf26c6c4a31b19337607e8cdc9a8f088c10a81949a5700b46e4469b89b21a6a5ccc02b1731196e708865b1761330e1718d2319851b863708cf082270f1c6a38c5f022639246954cc19962070c2348ca506c60e141c68cc09cff13741ab8cb898eb14bc29481830919306e3458c1a89f70ccc27d41b5836a31d273ec4251cf70d3c1b348718afa21c266ec1c519b932566b5861f0d16325273cc2b7023539de10b8229018139160c4818f163124663008918997f0b8c65f44cd8a72133231fc0290c7d059607881648e130d2c3844d93835a364a720c24b1c890af603882bc86e315c47204073878601ca057c0af06e11bf61dd86fc982700cc60944fb85c613ea5d5c1b1175534fe2da833c973332845cc8d3e9ceb0e146324e739742391a4b3ca7112ce25946354ba7800200145d340578056062402b4e7185e21aec1eb4d3f9c6606240d683111a5234fa737c55708dd39b60e1850682a706ec0a9469b88f6073434d4e6b8586074a734c529058631225decbbd062a370a733c0391b7d399618a832e9cc7155c2a4839298db04fc6e28c6c98570c946154e61871200f42a04e5f864630aa72ec3250ddd346e1a58d1a987730ec3174e5b861239666b48c9c9caf11ec26a83430a2537de6fb816a976b15ec5da8474923317e42ff89189cab2de45a9837715b5394e110855b0745394612386549c9f072c71784669a0f03b468342a187120a82726c3c101ea0fba0d4c9011ba2140c1f9415982b206a26bdc1c51af5392e00a804d19460be271dc4d5188d30be6eb86a5985e38ea2d4c1b1039631ec6f58c0c885710ac27585a90d49392607b8c889c8f041c6904e45896a167a32ec24b0aea168208cc607023106460fe865d0321390e00c850d1635390611b807f040138fe25a813e8cff162c214867e9c7b0d8c2844e3b85c6310a203c40708020cf271cc043020e338c00180548267108c09940658086019271bc5770b4138d615c82b30b7d38ce0c48e3480bb087c1098e3300ba11740cd405d83ea07c40e18ccb00ba05ba71ac0430c2235aa693c18b1a4d38ce0fa81f1006e070c0b34e3189ba310a5dcc137035a062432fcbb9039a197c0f2497b839a25ea717cd3b03c522360f981f1111a222a4bdc1cb12f538b6021846690cf017c4334c8d81ee3232669c15919a521f602f887c9c5725640c489a29bbb34ec61a49118072070c48848918712224269bc2e30072300a646c21d044207cc0fb80d51a6e3772488c1f503e211a40b748ff81f223fa448c0ff1919) (ReplayFast.packedGroup 6 0x36cc49b40a3814215d44988579120e15cc49c823304f2028c6dd80b380ee02fa051c0a102ae028c46484c3126d028e33a86d3016622ac05081570ae624e42bc8907046615d4498854b029624dc25589350b1635dc0ba82fd055a02ac05189288167028412880a7018102862bc89070aee249c42d807f0ae624e42af854b0a2e244c11d86750cf61ac43578129024224ac45580b312520da4050839f06fa0fdc1e78426816702cc2ea45178af2241c42d8577124e01fc2b989390496183c28b840f0cf21b3c2d8855317aa22aa2a9cd9d0aa516c62488575126215e448385731272157c47284ed029a111c2148935095612cc721455390b6047444b451784c609c474b890e855f398c63e4211813a029c10882af1155139e2ba8e4089470eec1f8444d910e0c04441441380a20642207c2371b6901f6040807d0e35103620782b905ae0a64142892f038a06fc20644018802139a206c2b905b2092c123821906c60d941ae844d0b6210342f985530b6e16d42098416881b0ae426882d9048e092c1b1844d06ba08c413185190a72145c1dd840d061219842518875086e1cec32d8b1501ca2b8239dca3101ca284a32dc02b031a1cec18b865b16c51cee44e811d1075198651a8aa516c2357c5cc8b188a2f14e428c83630a2e0b8c06184a3163217dc3308749023a1c6a330c6610ed6250438c466182961d4408e87228bef1cbc398814b0e75113615c84e70cc223142fb85470aa216d428b88530a72113417184a31abd104e6e483a4881f0b5c14c828505720b6410c8413022a39e4011840f0a2d06462b7814b0321104e15c82d904320b5c14c82850be6104c0118876882716d42db85f708260cf204fc58b013d254e12585a0929b01ec6da494b84961b6204fc177013d250e29e8363099d25062b2807b17ba231a497c24105260b4a492cbf31b4d060e29481830a5d1b1e36383fc9247137429a852892370e0c1c58c3c921b2d5c5aa8b0a8a7f31dc0e7834b19f511be3148d6a889b14e429b846e8893112429f844c87530ea462d84188dff1bfc63f8015033916be1df85af07e5242e3788d10920b16542c9830891fb25044a18607123523ee2428e0691f31bc41c08c1f197123ce10c8215023507fe04081fe91e3348c73f48ef8672071447685088d1b334434640d58386369415f80d50f9d23b62e985d9182d238629b850891bb351c62b48d98b5e303a468c223042a066a467c5090a0e170421b8e70898f135c0d884c6919705dc288816091770f1c06b469d8b321a743198c76917306ec0c486fa91672f0c6c948b197e2360a446c2db120121360bd8c4503351e1e1a783c306791bb62b3842a8dd70c7c65846a9831e1bea34bc0431a55121e0268487061918de23d81cd0dd915660218d6b0c522eb22aac4831cb5153e26b8c468a9b0e1c61044df864a0be2156c1ed055a2ebc26f45138496167a273c2b91891137e2b5827903f912be2bb8dcc841715e4105432b8ac6166a05ac0b51ae509ae6658469194a137c1f58dc6845f15342ad83e5071d07d618a8306825b01b4096419589aa0d2c3544119991638a431a406780ce06b40fa8119032a14ec58c41f580ce06c408c8067035a268208cc05d0232019c0d581f503e208bc25c803702dd08be03381ab03ea07c401b81668233019c0d5821f042604620cac491032a08bc13581b100cd09ae03381ab043e084c4d0811983360462117c19500ba266a0cac1ad00cd04662ac854d03ea07c40b38019007e11b206ac5f90fa5019e033826b0922046410f821d01aa076c2aa854d04260cac11789791292063c2f9859f12fa25ec45d819511720d7c2ff88b2845f0cac033826b0922087c10e80d503b61534109822109ce063c02184f7045e167c4bd84ae89cf0cac033826b0922087c10e80d503b61534109895912ae073c2cf84af86c60652195c06704d6124406a84e90a79019e4b780d50a9e14ec25384ad08f20464033895912ae073c1a584d50a261bac5fc86370c1a252c679894c80cf03542a7853b0232019c2a7821d0a76088410f8213045e129c25686370c1a38ac4d18d75111a26ea135c36304d5019e02181cf09ee019c0f38189065509ae485826a865731dc3158bf906560b3c4d2432b89ce27c41658037166e06fc70a426b843a155406a85f30232087c0ed8213044209ac4f3897712a627a40e78c770c6219c40f38365058e12ba135c26b0a76087406a8119043e076c4bd832b12b2256c4ab8d390cd63032195c53b043a155406a85f300ce079c0f282c703120cac63b862b17f20d9425789f1134a139e34b8cf0865703544ec4067808608742aa85f3043e084c110866d0cd62fe45d08c771ae2019c11789f3020a0cac1a48c7b13c6080c4f0426b843a084c16c894912fa035429d821d0aaa17cc08c821f03b61564135834d061225ec27384af1b920ffc72944af91da12bc028884d1086180c42444af917622c430188b284d725244be80d5043a15542f9821f03b60884027896b12f60d9447683151a6e25a208cc213043e04640cd4195832a09ac46c88f309fe124c477426b892a126447084ff11f5065647888dd11fa13fc24f88f8823303542aa854d043e087410982210972130c29d85f3032a046411789f304d60b4c2f089af0596171c1b289251232248a135c037037e378a08cc0d5095e)) (q (ReplayFast.packedGroup 6 0x23b430ac2170c291ea617482e5103205f43b7477f85d20b943e5817d0eb91cee27e806700660ba417288090b261224246851911da085c111881105a618043e4468d8f3207743c1459785ca1244174817b032e12742cb868d0a6e1222346c033102a205c25286050fba19f61af87fe8b2f12740cb817b092200cc2cb88150c92205c3b385f9048e1b6440c459785d20b942cb84888b3f0ba4172880902fa1d922cbc2e905ca05f428c876b0eda17e43b7449d89220ba4172849d091a085c5fd44e78eda17f43b7449d89221bd42c7819700ce05ec171802500361ea424e850109fa2e042b988ed02d61dfc3b38513028e221c3e5449d892205ec0198817093a20642fe860f0f9512760bd819706720e7c3e584e7081a142a1cfc2cf00650a1e19c82e906620b941cf4197892205ec17482e5102605f424682170446167c461849d05b21f320bdc2870cfa1ef42cb8491050e1cec33e87bd0d1a11e4171880b10361f34123817b1366214a0bdc03306720b8c1988509103a058c2fc8d43032e207c111817b1d351cee19c83311ada1cea429c5030f0215ec4768c171ca216cc3cb819f0f751a36346881a8f7b12442cf824b0f9919f6143849106723a34143849d0b2f124c40d449d90360b1c248803305c60b9c2cb86010b62202c40f85030b2216b465f89b308a90f462c882cb8b5a305a143c28707a21244165894517020d8c24b449b8f9e124c3e442cb850e00cc28082cb0b2e12741af84968597126c0e0850107a20a1c019853710a60b2c33e8db3092d19f633e8db3104119f61af80331b66200c3e785fb0cfa208a24ec4930ffa1814407449b892206641e84497892e3a7c3ed4497892a1ef21e8c2870922009400d885b0a02220c24b849b101a1bd46e2816d092e1fac24e87db101e0cdc171835f0ffa0fb40c583d11615220e3b2849506c61d7a42dc28700ce12441718025003625140b5885b11061d94249876b0b1e1bd45ec88ed0eb2092c0a6875d110f09d458148838922125c24d880d17b2092c0f087c890b71df424b8754850f13fc1438491107613f442d803290ef01fc55f485b86c60d9442d876d0ed618143b1485b893612743f0484d84821b62143c537050d19ee33d8776850f11dc27e849100660b8c0cc8287109a03043c4c1cd0aa50306060878890a70b8c1728b2108f62ca241dc2e905c6009400d89330aea11ca3dec4930fc11cee17282e909120b8c4d889b9137a11ec40946af9036204c346c49b0ed1167e19c8bd90b3e15d428246498c92205a33dc78309321dfa330c75d0c0e1daa324c8150c0e1f2a2eac7c10fc2181c3f145cb903e206c30087cc8b7f0ce419b824b1c6a0b522d8c81d1036181c3e6450790022074302881a897f207c2fe881c88df06f459d442b867223b447041df86ca1f7a094c3370b6100ce2ea833900360b9401981df08560b5c0e28903053a38f428485370a762db4143812905ca1d7c722866083bf00cc0ef81c51075077e01985d500360b9441d8cdd1af6077c2378b6d0f7a14ec0d6878088df0ce417182e708de32fc28385090af60e5c25f8e550ef112fe0f087df097e1da2237c3630a761ddc0cc81e10ebd077e00d8061107603dc0198d7b19ba1754172805d0b7e2db42e583630a6e1ddc33081df03c211ba2e5c2e511de271c33d89eb176625fa2dfc53b0d5d11be016885314ba2b3c2378ba2885700cc21584618a761f32215c2e50baa2db4022c7c106c61f32019c045171600cc143842b00660a1c5c58045066e008c1728b3b037a1dd402f846101b6334412987d10b961f341b283f1187e22bc5b4446180660a1c0228b8b167606f43ba805f0e6a038c57d427d866e008c39a827d0d1a1f42215c1bf03621dd2143c339066e009400d82d7191206fc14a8287053a376c0b7824705b2089c10e82b911a216fc2308c168253091c57e40458baa0b94019804505922cec6fe8d970e75011601981430baa0b941648b3b191239246fe8d9701be01145178a17147e2834508806d068a0124671404585ba0b940228acf153e2da4577806f86ee18d2022c315008a19244298a5d1312262c55e8add068a391c08383af1c72338c3158beb025201bc38286a3088210ac1eb48538d1e2c046458ab090770b2459d473b948a1cec5c78ab71a162b7a3a8c62b183618b2019c5d50ea200ca3decb13062a287a3a8c2e517491cee5b78315148900ce2ea8b1f00661cec5228e33156d1cee221851d02fd1c6e67687c284cf099c3ba826d0f41099e13382650ee109ee38d877304f61ef238dc26d04e21e12369c593044e08ac2c88c068d63006c01180610e7a047409287530f9a0a1410c88768d5f0ce422e8e6c8cf70ce41988d6d13e919865178a0d14862ecc523465b831e15622eac2e316a509ce39a87b304e61f420c6c18d0632325210cc21917dd16d62a58e228b63008c06b828f01b910c62fd84308b17060c389852887b30f646334579878a11522a9c1cb152d145e0c78cba873f088c24682c286fb23c417c42ad86920eb45d5427980520ddc18c8d5a84770c8463f42338b5a15cc2f04211848e1b62090c57508d903063cd86070f3102ce1b6838e8147098c16b40a192a6157c2bc8575120e24c405082510146244c09088c902ae24dc25589350b1605d464888f50166052c11a81ed040219d410880c08243) (q (ReplayFast.packedGroup 6 0x1fc39b42c785561cfc14a809f00660b8c012801b02ae2fdc6e687410aea1cf45a784c30b8a05b42fb8b0a855705ec39a80330c161ce41b2873c852b05ec39a8033066e0ba417182e700460a54155873f0c16180439c87430e7a16445c985ad00ce035c39681a7182e09742bf87330e620994571810715010aae0bd8735052a027c01982e905ce163c15587390c061cf43a18067034e08ca155c17b0e6a0a545fb871707ca1cdc011801b01260b8c65a873100fe2b1a14ac033066e0b8c00d82e700461d041f986070e7e12bc65a857701a9091e40d881f0bf2207210cc5ff103508562be839483bb26040d34193856a385a0bdc17b05ae064c6ce81dd05b20924358872483bb0ce4171833103b9064e0bd833905c60cc40c982d903bb0ad415c852f0889064e0bd82c70e761e040c981dd0f2d064e10a821703a505ee0bd80250036086416b829500c20a741558217042a091c0c98365013e00cc17482e305ca05ac29c848f0be63a0c4a143a98ef61d8c0ee8790855700cc36c8286852b0b5c10c803305361034143c36502d508661258c9102f612ac260833705c60b9c19882e504321b6416c8879056e0d943c4841907521e2c3a3879d0f2a1e443c783f906022d0a12cc40b04b1081617482e50f7905ee16b809f06720ba417182e502f60a6414e8295040a05f412382d919223a641434205813e08146ed842b05560d8c22484610eaa13b43b2446183621ddc3be8d8d0ee111263b687e3101e36343d7442b85c62d3a155c781101613b440e420585d20b8c012801b018611b4102816682f705ec24e82e3055610ac21882d919220a1e14384458f121e5a218c2e905ca085c123848d0d5d10ae0bd82ab093a027c01982e3169e14f41b18365036210ac3bd42ab8dea092c5ec8db7055510ae3bb82e905ca1e0c33d85ff094a05f428c876e82f700cc14d842b0e7a0d940bd442b813e0b8c011829b0526127400d842b06ca20743d5843101221c9403d8c89157e2b2c061843d101510c6019815709a2206c15c85f9103d10ae0118337050a036c14d8293013e00cc00d83f10382024404c84af09a20ae40b541c185c60b942a18c8916162a3c5a08cd316ad05ee39e87390e8210342fd8742828f06c45a740d581220e5204fc0d5086205ec0a3809f05ae0b8c4db89b9085607047228a268863051c222803302f60b8c5ad8a93039e1e5c1728b45009226dc4dc80d505ae23b43cd836509b210c43c8444581aa0ad461c8c9082d705ac22288070bf22012222c5ff0c0a20920b5c821104617ec40141478a76051c0b54201843a0b620b5c3390a1203540e282d6828f035404f818702d61d1422280d5116e027c17187810f5607740a38797132a265c476865482d703546d780d50536185404f81870a06318c0bd84e906720ba419882e5099605ac2478d33056a19544978213046209242e887ab10160b8c173814b0ade112436886cd0c321c0c100807708c21fbc28dc57d072d118603f859b0e4d05ae04f81870a06318c06a829b06720ba4171801b0662008c15c85ad125e0b4c388821304921744649809710161eac39287ef029621da06ac0d5038a03541cf809f030e05ec01982e30f9a019c23089b911da25143e8883b0a3503561cf809f030e0b8c06a87750b561d140d7816a8e8b009400d8dce8b570e7c06a877502f60b8c0d78b268a371f3c0cbc60506ca1f1a06ac39f0f9a0e7c04f8033032e03543d0419789fe1f2428081c305c6052c0cb8b0281ab0e7c28087d109fe1f242b381c3013e05ec01982e305ca369406a87cf0a361ecc30281ef0b561f1c3a282c50816142c20888c50a1e14d43e287cb0cfe2d141ce8b588e8b1ecc19b82e300461d2c06e805f04e61cd4397c0c515c51756712814702921e9a25bc7c1096e12ec2d844b7896e12d42ea47198e32209430188048e3318242fe88068b2f165c410860b10091c46012801b08ba05b2380c07f1585173e1808b3e865708fc19545b9904617f4410451b8f9e1f4c45a87cc83b30b140ec450b80661f443e785f90c0a1f4c6be87c6832f1f4402f827304fa03543d0416b835a2c0a04fc51b013e00cc29d82cf0f99027e16b851b013e05ac0e283390a1212e44a2416b813e091c00d816b05a60a74481416b844e08740ea409f8a360ba4171802500360b9404f850b0ed2019c29a850109fa1d543b2816b116e1d640a6899711da0b4c111848f032d142e04f84458436084c0eac8ed05ad027e28d817b00660ba4172876d0ed214d4222876b0bf218143b78763057217cc6be85b90e8a1d6c0f786d9042e08c41248241091e1c643ac8767118e1c0404f81d50ead111628d87690eda05ec2748339095612d412587670a161d942148567088a1b3c38885cf032e0b4a2e7c24b04c60a64142872f0eb616ac2e783d31c6e1d8239dc769048e1f3233ec6050f8d165e30386091005154e69d81e88a3705ec24ec2e31699065e3b382e3056a0ae43ab876f10f214442a9417b85d20b94248817b032e12742cb85010a361cec33e84a1093e1f740be875e8a370ba417288150f0612240be851b0ed607743cc467d832e165c27e850100ce05ec248833905d2009400d833105ca1cec250867d0b2216b42e888ed173a05bc3d487bd8a3212223d4c1990ecd19f603380330f5218042ff877f0cfa0ba41728593091a) (ReplayFast.packedGroup 6 0xb2e2dc86070c022092152c491041607fc14fc17b006607c42bf83d1059e1f4c2ff87c7052b0d943e641ff8026037c0bd80330036008c0ff80990afa09f41f282950c1604a440085910b5a019c60b429585c61f1c2ff89b3136a0b2c3e9427d8026037c00d8023013209be2be82e305ce0e3a0ffc01302f6027c17182e7042a1e8411c856504ba179413188c70e0619dc0ff851b0f850976019817b00260a3406f82e304ba1f4c2ff87c707ca1f0c04081dd158609bc13e87b2851b019c3e6425d8b5a164406f833705d20b8c1738023034e305c2be87c307de02045c98ac301ae09bc12e87b2842b00cc17182e70c02085400980df013e0cdc00d8023051a1794030829101b60702147c29100c10a3600980df00660cdc17183ef051a0a3c1668ac2851f037c19b82e3004608f45c980d704ba0a3c14a879f01021eda14ac2690e5d0a3e3a480810e9d0a3619b80df07de0ba417182e70046176c0ee823d0b222e4c45e81a701ae019c4c78753018a1eea11ec7f501021ec20eec2e905c60b9c4c181dc841700cc0bd82cf0f9d059e2bf85b3051a17820afc7f1013e179400980df05c6009400d80230bbe2f5c2bf880d0f5a0264040815f052205bc3c18163829a2afa0afc2e31592037c19b802301b6150a0a7c0811591052617482e30aea12d423641479002182c40d41298252201c30088028253182c30188228243207c30188008193069c063c213176d004e01982cf0025030e3fe860b1019004e009817b013e00cc19b82e905c6031c064847501860aac2bd85830b02124425b87cf0fa216c43d083ed0bf212e425388c70fa61f2c38384610d420c6a064c0c700260f3c14a817b00660ba417182e705ca1f24222806701921f441f483eb0f8e1f0c2b681210eba2f845e887cb0f9e126c2ff87d30b22069c0a387a1118e1c0c1bc86ab06f607ec591412182f61f2406487d1013e0b8c2228b4f00ce031c009829505d20b9c09482a50242069c2ea8996825305ec14a801301921f441f587c30ada0fa43e380c7079e051c3d0814b02921f3c250812882930b8c063817b01921f4414a801307d21f1c0a387a102962c0c04f85730bc216cc3d9805f04cd051e0bd809f006615fc6d285e10f9e16b42ff87d28193027c1718b4f02f613b43ba805f0529031e2228295004a032400d80c71bee098c0bd87c9013e0b8c5a781210f4215bc0a287cf0892168a090c2a3053e1f442768774818f05ec06487c90286004c1e78295013e00cc17181210fa2159c2228b4f0b8e13b43ba80c70f9e18143e383e70f8605140af875d09422c9c0a387cb095a1f041bc823c828f11e41af84ce828b1f240a182e9004a006c17287a102da36c45f086790f961b3c24984290895031e09084450192004c19b80250036031c1f68577196a10bc0b640c785c600cc0bd81210fa2027c5a785c70192004c14a801b00460f9c3e180c70dea055c3d0871d012e1c02063c0250036031c69641218192004c1e7829502f60fa41f587c70f861f340bd87c90286009400d8121028a1f3c5c08e08828b15b40bd809f006617fc3e985ad040a17843e5857f09261e84094c379118d04860bd87c90ada050c04f8033092204843e785ff0fa60de42d688c70bc215fc3d0412189221f242b68143004a006c5e884ab02da1f2c105842900ee112c356837a8193004c14a817b013e00cc17482e3019204841f4857b0bc21f1c23685ad0fa617fc3e684b50f9d04860bd809f00661f441718b4f0b8e2c8a064c14300260a540bd809f00660cdc17482e304c60324152829f02c61f443d0875d0ad608d40fe86770e061114090846d0cce15d41f6835f0f9e08f43e04121896e112411e87ce819305ec04f82e3028e1dd2009c29502f6027c171802500360e7c00987d10bca0a8c15280c902ce05bc5dd87cc819305ec00987d1013e1794152877505461e841718bb50f9205341cb401382f6027c01982e30242004c06187c9121a17145a7401385c600cc04f8121085617240bd801305561f24063875d0296052424640c789861f32009c2e30066027c090842b07f217242e0817b05d20b7417287cf0b6217e45a787d30b8a123c5f084c509721f2c3e087c906020bfc18184ed09d61f143ba8411053e0a3c094874b0f421ecc575814f028a031c0648012891f05ec01987cf0c0a1f1c2fc87d3013e0b8c2e085b1169e198424787c9096e129c23087ca891f13b40a5848d8eea0a7c3d04461862205ec04f82e305ce0b9423c8301099e1f147418bda824300cc2e0817b02421f3c0cbc1970b6104861718033013e1724174844508920484019809f05c611142e48025003636cc6fb4449804a006c25a84c31bed11160bd87cc88572c342e28b0a87f30b8c1728b470b8a2d021cbc2e3164902ae12782e305ce0b945fd80ab073212cc3fd87e30b9e205a163c577071d0aae17482e30aea11d2153c2e905c611b423a84bd1bb50a560bd809f00661cd414a82ab0e7e0a9c30486030e821d0c2b985ad0bbd0a9e155873f054e32d439842a785561cfc14a817b013e0ce4171801b05ce0cc401181f9058e1c5c04883f90e8217942b983970bbe1cdc60e85b300fe0a9c5658ac9157206ac1d783d70d7a135c37243f983f20aac39f829502f61cd404f803305d20b8c17385c10bfa17243a182a9169e22f42e285771592))))) (q (q (q (ReplayFast.packedGroup 6 0x1c943d580d5179a231c3c087031b3a19dc4a6873c81ab1244218407b86ca01ec062c051103501ee1b287df008a027440f82b9073e0b5c16c82630492090439d87250f5612945e688c70f021c0c14c86770e7a01ec20740a18baa1d943ac814d0ea90146022824b013a014436c881e811b02343f44051808a0274028894b0b4a0282028c04504960c4402886d90156019c2c78045013a004c19c833701821ec42bb80d51c4101461888045049602ac04e801300a20dd406240518622011412580ab013a004c02884af018b1b640604051808a092c04e80c500a21b6439540c58156092c2bb81250fd50146022824b192202ac033858f013a144c2178c17092212ac2df8263018a014436c8810818b1b643b74051846e01440c8817302ea1e52022c09d073e004c17482e70fa605243d081450f9a02ac062811d0f921f2c38e8237008a0bb424a87c30aee22f421787b30eba09c40ba8412808b0e7c0224145873e05120a4c39f196a05163e781970065047605587c90026094425787c305da1f042608bfa81ab0904159828305a90276019809d0bd20a1c123409d802600cc012801b01aa027408e809f0fde32d40a487af0ae2183c32e8491101e0bb40a287e2829300cc04e811d013e1fbc2b480d50026009400d860f0cba124404087df028b0e64258816d006620742c485a70f56202c3b4881303da08d40a58429028a367c3fc83690c3619d436581fd0b8e111a0a2c7ab06ea006c01180970e4a01fc560411d903a17ec400409d81aa1694055809d101e035412580130fc60bb471b87f2813b02ac06a824b0bd200cc19c833105ca17ec04e87fd06be32d43ed811d02ae32446cf84ab0f2614cc3fb88090a220c045b2411d81561e9c1af87db013e1fac00d80230e46025c03f860f09861d940288a0e813b03542d280330bf60354125809d023a051471b87e8828b035412585e9004a006c172809f196a1e940a28157192236cc6cf8e19095621e43c687610fce1fb4288814b06022c420a2c09f04961e94092c721004a006c6d98e190ec2052c0288a1a823b1f6404f87d4813b00cc2fd80d50496162400982e705ca0bb43ec860f092212ac26187dd0ebe05d465a87a303da08d40a5811d0fae0e946cf83a7013a1c7c3a6837105622eba08ec14b046a004c17685670b4e0da408e8619014607f208ec4290b121b6c2a288cb03da07bc3c587a30f6a0a0c32a40d58bd20e7c0098033029e027c3e687c301560d7c3e482ed0f8103262538204813f0b8c00d82e7004612bc2bb8e37013e091406a40c589560812060c7e510220bb43fa40ab815611dc25a883a815713fc0a4409f85c60b9c1f382c6811b0bb43fe408190160bb43f7407d80fa1e9403d8720802700cc171809f0026037c046812501820514064811d169e020441285c515920e4411e4081806603240af80130bfa031404f808d00660494064815f097e052440780c10f5e051400982e3004a006c12884af0fe602ac70c808109ce052c55f415f8026037c04680c9028a0474060817b013e00cc17187d10f422d3c2e28ac900f6020438e84af0f85053e38c87d30fa217ec3e340c981820494046858f0026037c0bd809f00660ba4012801b05ce053c064815f034e01840908bd10292071a090c1210f99057e0338121051903260a7808d0b1e0ba417380c9029e0f940468bf70ae60514060801301be05ec04f8033066e0b8c01185e10b66036c0af8ac301c62ae20afc0df109d053e0468573028a004c06f809f06720cc42f285df183a07020a2c0c1011a004c06f801b00460512092c0c1011a004c06f801b004604940a2c099095e0242092c17b024a0e7c3d087d1011a004c06f809f00660ba417182e7023a172415488bd0aee1f0c1e9814e824b023400980df013e0cdc2b985ad07a2177c1098e12823b0cdc17182e707e615dc1ca40c5824a1ca2060ccb5011b082c04681450182057c10a81f10afe0f42060c08d006605ec2d883650b2d02360a280230026037c19b811d01b603140bd809f00660ba417182e50f9e1ecc2c381ef02c616c43e88273169e08142b085c30b8a181432487c7011a1d2c28582c50822102c287851f0f8a0824060854702ee11b43e4849b085205845a28b590daa0e7437b416382f61f3c0a280c5051a0f442bd857f0f9207fc25084930efd057e0a2801301be0b8c00d8023053e02642be89b307a10516019817b02520a540198013023a031417182cb041618043df881f04d2019c0a28b2305d20b8c17381a71b02164c4dc8811092620620a2c29f04fa085208ec01301be05ec04f803305c6006c011811d0252051416585b302ce35fc04c82150fe21eb440d808104ee057c0ee8ac2828b00cc0bd811d0252004c06f809f05c6006c01187cf0f9a1f4c2fc87d10b66059c6bf87a101321f0c2b2825d010217945eb8263052205143e481630ee904a60948c4c823b05ec01982e905ce22f408e82590b2e1f3c33e87d084b3004c06f809f066e006c2be83ef051e179208ec01301be096413040c58026037c0bd8033054a0e7c3e787d10bf218143e987c704b2098400980df02f60a941cf87d100661f3c2fc87d3013e0b8c2d88b4f0b8e171430287c704b202343a585390a1502363d980df066e0b8c17380c515c62bac15483f3023a023438e4259866e008c06d825901ad) (ReplayFast.packedGroup 6 0x41c12a80e3019d08166928b1a83ff0d5c0ff4201878a03220ffc3c509ca03220fec0b914a5076e0ed8ca083e719045e180ce83df0d5c1dd8c0b0252139407f891b1a9d07b61888d2883bf0b2406241dd916618aa0bbc1770d921acc23e41db835a072c641862a83ab021c6e841c781e2070603882bd024106a605c8e1a83471c3c0e78ddc834324047428c6e832f07340d1418589b61a8a0c0c2c9165505f61ab8d6d178e03220bdc0ef0d0a1a1a0bac0ef1129004e00985ae82e7004c485416d802623620b5c01307bd02d600980b48227004c08940a5802602920adc01319a9055e0098406829b004c71841478026149a0a2c013180504a60098c428243004c1b9411180263382069c01317810326009833c804f004c013400d8396003203ac0f900ea354a063c38708be2402006c255076a0444663862b0c822f0c00680d281870ddc1ea400d801a0682060c2c117d2076a055cc8718e1029e2de825e814710dc653409f8b2637ba04ec2b91aad025e377838901fe30c427d81a8811b1604619408b81fe35341e08087802601c401a8c5f01ae0af408d88f3014e02c4662815b0121020626a853e8007022c001808680ff004c07a83c100e2334415e85e7006a0dcc1f8840900fb23cc4f6811a808b004c0c08185004d00ce0098c491a7e082200dc34d063e0c2c72583088027004c00d803302e500ee0248328806700cc00d8045103a0d8c4a580a28067006c04e40259c3e2b5a011ca3701722b5a00dc02301460d841b18033028e030c10a801b0046028c1b183610066051c2ed82d68037008c051836106c600cc0a3807f003617946ae829d00c1008e6d7857303de00cc01185730b1e0ba417385a10426069c137802506c60d94055808d012d009665a82e90046163c17385730b42084c0d3826f006601fc090836101020aac0df816a804705d42b9807f066e0cc401185e50b3a2fdc65a8025097612d4155836707d2027c39e80db007601f4050cabb01c62b12012c2e50ae616841278cb517ee01fc2f280330466009400d816d01820fa40ab805f012e028409440c185c6006c173802301220e5444c836106ca020203fc07f06c20d94051809f018e092c12780810a060302063c07f06c22edc05140c18f9a1da40f0878080ff03042d6807f018e053203fc0330182164403f8363028e03240ea40c180660304051836301850306019802500360cc4172858f02ea055c04b83671aaa019c28084fd17a2051437a88ed126602840608b0506262c620abc36302ad05d60f985b30299055e6d78120829b163c2b98c168183099c3d981ed0f3d0236046871b0c0603020a5c0f7120504a650d8315161d028e03f801b0066027405185cb05ae0a7414d80608193084c10040a3814601fc04e857b05d20b8c27e846d09720774033803306ca04a40a6814b0436089c169829b019105362f28d5d01930a5c6ed40a380fe028c064833100fe028c0a6836700ce00cc0a5812904362bfa0a6c3e50139052e03f80330252027417482e702950326137809c8187071c40f40a3812e020403f80c1041600cc2ff8365011901fe05182e3018601fc117819680ff032403f80818102025a0a5c1a705ad032603f8591012e028c2d681c102f6084c10e814b01921eac11c839f0f9a0b4c268829d04c61c944a0873c829701fc40d40c985d20b9424884a509321da40be8812818701fc19883668147011440e807f812e019c061804500fe03240e0881710421264051884d0f5d028e15c84d1008a019c0e0872905d20b9c2b288c70e0619dc05188bd0b021fcc15f826302ad028e20680450f0a09ec1088bcd0ed901fe061804505721344206809700fe1e143948821101e08fc0a585630e0619dc42687af014636e203fc0c3057213442068067012e0f440cb855f0afe082c144817503be053417681ff03fa1df4463823f00fe09b45ee414d8f4a1fac3bc814d04da1be2061c3650185077e3db82ed0f71030e04b806703be030c01941df80ce025c0ef87d1032e070438d41df8b8205ca0bac491094a05d2061c59707a2065c2bd80c305da1fa430587f0838315ec1e84175840a05d204bc7df00ce025c0ef8219046207040b9423183be025c3e087d90fc2182c01942198f821f643f286030065025e10c8231057213443ef871f004a006c0118067081a0f443bb857d0af615fc3ea80970fb605bc3d1807f029a2b02118c21903be1f643f280330bfe36bc3f04219808a1f8a10ac2b907a2084c16c420b8fe21f84176880c83ff1c7c176872283fb15ec2bf87a683df031c1e841ed84ea1dca0eec2e905c613f423a4147828e1f320e3c219100107062b983d0832f15f41e84115856e029c08a419196322c7423d8b0e82f70ba417381f108b105d624b859f0fba127c40a4173873e01143e8409d808a0274412416b8aea0a9a0b1c02d111d05860d786be82bf0b9c3c34157846e2f920aac91104d5053e18b869a8297127c195414986a23a220a2c5730a2504961aa8486808b1704022411d8052190a03ccb9700f103560148d12818b0384612407b8a722fb2028c1b902a9011606280450066014403d850702d6084436c821705723a5406a868d0ed5035630283a8818b0114019805100f605ac206850680f701ec1af80c5008a0274028881f05720e7c16b82d904c608c412482410e76)) (q (ReplayFast.packedGroup 6 0xa4437e401781f2337c06c81ab04a6365400b8d44841b374c15a8216834f0b240eb81548183041c0708827018220aa0acc02b0086062465b40d9869613640e8813702b201a2063c20f0afe16146f840ad81f223fc1928dd7070200e426f84511cba031c63281a704ae0cac06c842511e60834056415584c6041c0718337124a0b4a040cd150c5500060008d97010205545468aa5150a280c1c18aa7199603e47008a66870713540de8c08849f212c1b1884483d318840f441558102365c2878353154a25c45428a9b02aa0b2455381bd1406063c2cc824f03d502066cb8081146a2cd4187cc77059233a431841919b2e084459a40818102365c01b830f070603e46ca8ccb035606421c1cd97070506460c886a9146d0e0e1878383071700b418c865a870728847008a128323073c0c8869714410c3e512831316450afe045834f05c906460de8c351bd6184a09dcc3b1a3502066cb850f01020d4c0e7813b18ee18c4338819113a62cd40aa81a3170506466cb89c3165e055461a8b6a8277365c4aa8a23145a05540d18a408103365c2878353027625440aa80808277073c63b818f0c6218b4338869903d216641648b2c810328dc0a98a2a800300041878a028003000458c835f14690006000831b14362c24722802d06321562000c50f007200046bd835301022c6451a8b35039e062463b82c9037238ba040cd7b0102073c09d86a91a2e06e4596413b944228ac16481b91ac5020650d869d161d0006287835300022e0c15f8a3480030204000818b146e2d8c015813a8103143c50d8b1b032202021bdcad715ee2d3c51b831919150de62e3891e86e70b3c2a94229869a0c7c627803f0036150422b836b074608a42458d6882a7073c3878cf91cad00060c581bb02a6000427b41538316073c0dd815286e310942514369884a312c0b684a286bf077463b41d983b2105a1a9c34d118200e400d831f0a82007c1c080b507460cf473e84f90a79054e27b81e50012054c336433d86a60eec06443399182006c01c8541054b398c15241d983b21052068cb2301a22ba219bc86711410cce16b8181039e23aa195c3c10655054e329815282470ddc091433186ee2b02195c0f907e10ca61da8a128027365c6fc8012857f391458c82bf15490c861e380c88637062c18d430183960c0218dc137035a197a189c1af0d510c3e5dc8a768167072c0594303839a2aa2180c1af04aa235217fc48306aa31fc6b483a285d32f0c5ca407f81f2332c03f409b8312015c04d805885cf18a471642e5878203d40e042e384aa21aa16ec2d70302215216dca1305ab041c66f42b381722b02039c1ff00e635e4635838d0566352a162c5f507460f2406b42a7946608ee08782c480e70e14039408d864218342288dd704760a9c0ff808c838f0f1c0e3412380da00c41d780e504c2319c496812310e50b4e43e88d685a338ec0e786e70ce630d2059c1cd1565024e66280b301250b3660084891cc60bea165cc230a450b1e05c8ac6858b04244fc422186920ed407182691821087e221851d05e50516110821f009e05120cac2df032a31da155c3091ad20aaa161c0e11ac10b0616f81951d150aa63158068815b03e412b8ce51a8a0aa40568e7880270e2400942bf83761bea15cc35504e5054e0c5843d02a5026600e809883ab03c462881d4818b02e406242b78a9639ba009cbff1202115c378803901fe0674659801282e3043c0b842ad80860ab204dc0b701350ace60f88fa8563041c608417387160e0c0b942ab8bea1c32153c32109060d5472c823a854b0b6c04641958c66065214fc4650a090a6e1a58cf481870394061863d195d084e0878dcb19b6084a14cc4371cd909fe340827e85030a0414c860b0c06251a14cc281124217fc48e42898b760a2214bc3331cd102ae07280aa84d70ebc1354075877a01d214ac1b10c6d02362ca808c84571634353422783623a8210dcde11809027e115822703a6027a0cdc5490aa2178a0c9c21b0456066a0c1c19303050a3e1e18578851b0f1c20d4289857e36b4238428791fa246449f85fd122d060e0c181d30a5d0a0e16282c10a5d0a0649e893b0c02245204bc891012d014621f8050801b06bc006427d84aa22fa13dc0ed04c1096e2de825a84ef02e40218d0684eb0d5426e8535090639a2139c2bf1b5a096a138c04d048909be01a80f100c109b611483a3061d09ae07281070692107c1348dc080a3014463342698c9a192c3208ba10e1503a6211810701d1085e10b82d084cf072c0878d9a84c3319c35d80c284bb0ddc1ec4259835a362a0bdc5050b8205ea109c4211bc902ae1a28049015507de0d788a283e307dc0f8822104262422128c2cf0189093e0ae866a80a32f24028424b838a177203cc02b0312119c30880790c5905f60ff817c80f301e4029412f859e108c09740ab820e02aa124c41f1b1107e60fc8280848f350c2ab83cd0a9611ca013c071004d08ce1198466848b39ac2964235838608d2120cd05019108fe20f8242804b00945a7423d8426087c0cd8e14847300b463082f0846f088c38982c2846b11a45d44013802635e20c2c3b3030908062708200846730543184231966e08be1648ca1039606bc6cc42198c3a058a10ac3bb06ae302c352418d805a0632108c1af019d082e50c843d145107ce0f9862a819f) (q (ReplayFast.packedGroup 6 0x289451b8a0f036e0aec50d8a3106ee087a15dc0311436110c15d826d8a7204941918e7d04d90aee51a818b044d06de0db82af946e080e2d48a3a836f28c40e58a371b2e28840db82c9055e0cf4190820302aa284a157c2c9036e28cc1a4826685571aec6874137826e346211bc3510a6e137422d80338b1608dc019409d813a060a14fc3510a6e13747478528827f371409f89008527063c0f240a78b76029c064428589ae072c12b41e58362079208fc255023d0a0e62e854084e306c46c841e583960792136c2ff0a963202092c323024a120c29c84cd0d2a1322113c1bb026e38443318d18841713741a88cb9007214dc6b6831f0a820d9c1be819704450236460831f1bae160415783930ab602320f8c18f044d07be29c835109060c8c18485291ad232a20f2c1e50cda19ac3378bc317422ff45d38d6a83bb0d4424182711b5105ce2e284ee82d703fc01a81f103dd026601a816b013205cc0ee416b813205aa0eac3c10191025604a820a832f13741a885371ada025c2134173828a0d4426e80c90a6e35b422785050bae07520b5c35109ba032401a85371ada03fc1de81f104da091424285d102e60fd204cc35109ba032401a85371ada03fc0b583bd077e0f741b08ccb03e206740d3850517be10b40cb8b3d1832160c04c4273807213741a880c90a6e35b41dd8223120215046b388f084470db40ab420989ba0d44064853707c6017c6ac41dd864e05220eacd6d0192051424081a6832f162c10481a704461c4a0abc37f053e0e4a03ec4dd06a203241e5815b0a6e01c4078827300f904f61a4853717421b0403483fd039217a40cb407d9bce0a0c03e40b182ae100c2908308809f03fc0ee4045806a03c4030808707960cec0b28385071a01c40a283510da60754635813d185210d4306804506c6013c13980b11bcd093601a80d684170d44172401386a20e2407f822d0026353c36940d7857e03c406b806083f3072c0878349075a01a4008862a81b3398404680d881e7010c0fc404181fa00d40308dfd00e203cc45d80d304a60a2c08284e3012239dc0a085150082047e0e58d351729045607e803500c237f40388115010e024c1e482251cee09346ea81d31b7a0a2c36f8e81071e05042c08027099a047c6f0820a823f072c45288e9023e221212bc349076a2334698420b8416289a07dc0e51c4e1adc097409586a20f0407d809504ae0aaa08ac0f100e20a4c1428091022a379a0fcc1890c223a1a00cc1f9003103765f182bb01b9046e2bd812909c607fc1dd811b0bc10b660338145063e39f2093c129040606c40e58365024d080e21283bb06a214945fa8202824f10941dd8351066e105c20a8bf30bde051c16c88491056049c421436580be20f219bcc4b10e20dc2119c1b104650af616785c50c8d095e2128c0a83df10940f7422d86a20d840b3c365066e375a090c3c10192138c06a8075183d046e0808d9719de0fca07ac32306be1bfa04ac351078203d403885e719d60af4090811b04ae3754116891b012a059c634435f86a20c8c2aa42ab884a0d441af40d986a200e4460831f120a150415b858118fa34742ab842d01e203645c882aa87071b8c3288e26807b14e404f803c855f00e446082af0a810da612a80aa807b00f419284df1cea0bda0e3c357038d0d7e0ff83c11236393219bc09f0a990b5622b80d4834709bc03f8cdd01ae0d3c14d40d780e203c401a8087012608946ea80d6821b0b54045404789aa073c1a582c9037a068c61a8d9b0cda19ac087810d17f22e8437484f31bf633c45d68ddf0e1210e402385ed0dae11fa195c1bd10810ba6174862a854b0a9442e43219b2e0b6e07c81dc85ab03fc6cb83bb1a9201c40898cd108120caa152c36510bd0a6e66e81c6852f00f46df4291859e2e7a12dc34f022502d61a78320803f075c423401b807236fc460834d063e150400d801f070a02d466183a281af03c403880d704b6379a132c31f0a820a9417c421787920f2c22a8d50814b31ac6274027814a009a107c20f10b20d84430420f86c6215a106c34f02be330a0f3cd3d0c563502067c463019e08a204dc02b013507761a78368810f03c404340c3875e030a0d3c33b052d01fe66e807e832f0d44699415986a2248a06cc905194503561c388f8814b029402740cf88c600fc18f801b0a82313c1d0846b0725032e5ef8bbe818f119474240ad91120d8c43f40178002032c07c83c101b2033c1af80cf018e254405684d903b6005c5128a2b021e1b741a68323146628dc2128d54818f03e428780c7039e03540c48c7702b218c405c8671158a04e616481b903c50356510820d141d033e1e080f901b2286c63b86310ce2073c28780bf0566075c58f82cf03ce212c0d8853b1635032e00080cb1a9a39740d580cf01aa337416d88b905aa2bda06ac1cf1a9a06ac1a580d5008606246c740d5839e35340d5850f1442069c50940cf9a9a06ac4ce899915c2286c584829b039e18ac3188bf90c822f0c33880cf160e337458d84d5032a065c606813909e60edc1dc85cd1761032e06580d506be283a06ac0d51426041c0ee8d1a81ab02e40ac40cb95c22b0450d8107053602e4036863501c218ac31788b106ea016c320864f162e0354065812b189609946fa420d81d607ec164888b041a21ea06ccd4d0116317c15e84250946) (ReplayFast.packedGroup 6 0x604119400d9bfa00346698b08801b0d14170817f020e00345188c791629004601a835101e201c41e38113016a071c03080db09c60a2c0488e770282009a006c3af00d50016002801100aa00345a78b4b1692068c66e810f083e2ba41108b22801b004402a80a9049a00345968b5f16ba09ac576400d9b4201540548d210c5619045e1800d16660844579400d9b423484317864f00aa02a41a8818509ba14dc06483ab007609240068af0807734843168bfd0c561c14319834516622b944d589a71442107c01d80a101ca00b45de8beb0e2a0f5c1ce86ec830b2dd459b823f15ed02a666e8dfd163628dc0548d2480230154045809916fa28dc5a780a915ee00b465d81891636365c0068b36800b00140c28011169607e45a4418596be07e45ae417195e205c45724011800a015400880e980920d145b888af1756094c1d583af18be2bca008c049068a00140878cd70c5603a400881f915e103a60028055006a13a4078807101d20454126400580aa022c0028b3f16962ba40068cd31646365c584400580aa35340d5808b05be00145af828515d9001602a808b1b423534287800482ff284c63c8ae0800b3484315868b009206ac0028e0f15e605fc08f8b17037e2cca002cd210c5a1a645fe862b178601241a282df050a2eac68c81851322284c1d88005062a0c1c6b5826717d500461da801082e73104196817282bb0d140248ccc810302046b8413d88aa39b2096c1cb035e09540b481f300d103a602183150ea23482050c2df18e501f666e803504de070c03e406b89ae06c40e580110cd218ac035405580aa05740ad80a115d22b1c09e84dd02522d241638c8b01d204b20aec0a116962b1c09e815d04ee2d2209ec0a11449028e20f86c6814304f402a80a102b6028c55d898709ba14dc1a88d6d0252032456883ab036e2b340f78ad5031a06a456041b781ca041c1a28269025e2b6a0d4c28f1cd904f602a80a30142056c1a884dd029a032409e8c8b0d1e2bc209ec4dd06220c6418a8149083a04f40f78af501862dca09ecb5d01862bb2050c13d014600b402a83510a6e1374569834901920eac6e5810f0c5a18bc34c86c301422b4420f83fd0bd214a423c81f5159a07bc56a81798632145a050c05506a214dc26e81d504962b14050821315b504f6051805506a213740ae80c909ba02e409e817903de06a45b881db16f506a601682771c1a06a20bccb5f04ee2d720aec05506a213740ea8da1022e02fc29b824b05ae02e40c08836827b0d4429b84dd0431028e0518a0e81d31074188814881470154051815b027a28c450980e9147504f60a68054814701540ae853709ba28cc518810f083e03b41d6813d0145057602a835109ba075429b8a331426092c0068a2081470ddc34486b518ce028c1ed40f78386085a02ac055169e015456381b7005203dc02a8043017e0b1c0ae8b4901da05e45a6818f00a6188c327813316a505e629c8b5302ef17141678855106a218c14e82dc82bb06dc02a82c701e62c241908d9715d2039c5914131831e09c2093c043031e364207bc1b700aa2d2c163810f1b9618bc327813116a5015602a8ad7024e03dc02a81b717060dec18c8d0b16ea0c84102412780aa2b5c07b8055036e008c05f8127199e322c685861d15ee2dd464d832104da2d8a093c539062239ec73e841d0722387c15240f780aa2b5c02a81b700eb2df41158b8a80ab015403a81b701ee1a5c56a40f78086049c5668e5f084a03da093c34515b60b3c11940f795a216a456d40dd85560bba02ac1b7017e01541e78377072202e4076883300be06c4420405580aa01d40db80dd02f20c643498627199d03760db8b73017203cc58c8d9706422cd40738af480ab14e403a8357036e015407b84831b520c8c72f807b06120074026841d07fe14ac06e80c3021716a457d40f786ee02e468580ed048a2e9202ac1b700ea02fc29c849100aa03dc2418da9064601ec0268e7d0a562de40e980b9059e0ad442a40f7836e02fc03a8b5d017239f41888cab024e0c84587405587ee143c18a8345005a02e466780550c3e1874085868b1742057417882ef17460c140fa843902ed01d607b8ad301ee01d40db82ad15a1091621182bc83b70c6434740f7836e01d40ed8b7106ee0e4405f80b901da18d44198af301ee017c1958b328433399410c41db80ea06dc0ed82770d2e2dca0edc1b700ea0ab40ed8dcb0c5619046738af083b700b40ed8245062a06a2122c53906a20d9c20e804316ba02e42418da905fe31fc2988d69003a0dbc06f8d090589076e18881a880eb06dc34b807503b62b5429c8acd064609b417f8d9715b60b5c0c085b506f22b120edc1b700ea0c541a283cf005a0b7c4c281db15a501d60db869700ea2dec34b822b170d01d60db82e50a7202fc03a8b5f04da02e46cb82dc80eb14e41a882df00860b9c2418da906460d7c136804d05fe365c12281a70b6a01d426983f31a62037c57d821315c90b9e1158b6685cb06dc1a2831505770b9c6674267888219fa115c0b9021e372c66d813083b7043c6e58beb0c5618b422084390d161a641778305030a08aa0dbca37036e28ac0ed8203840628c20edc2670252134c0ed8ca1143618ac6cb83210c822f0c51082111425099e0db8a2b009228cc66b86310ce206c40e58c0d1475087e1678266836f)))) (q (q (ReplayFast.packedGroup 6 0x22bc5d582530756036c057844d015901060098b2d05a22d9200ece4901e2332c04f8121016a05941ba8041166e28dc5be80ef0039010623183cf002607e411480e916bd009617580411c920f3c0eb81210722009408a834b15b202fc51c81cb016d0486724825b04990096175804103ae0f3c1c881cb02360484012837715b201c456241219102017c05f88db108e06c4011411b81de03b4562411585d639240d182eb079e0e440e1804103ae072c08a8a21141e06bc1bb88da822b072c05f82eb079e0e4402081d7008602dc56281af022a2b643548ad4822b070c22e81130a763612089c1cb059206bc72788d7030e2f3a085c3af1a02389a07dccff18ed02c61a5847b0161035e26c81e6819b03345cd8d1a817713540e7834b001702ec005800f19c501a60e583c71a92317c082825305d201a205dc1071a7a0aa205bc0b906ee211a058c1d109b233ec38740ab86c20bda054c00516a1028e56c801315ad027e19a833b0381026e58d8b1f1c162c52044cb831a062d8a042c2ed063a0214044869f01760692049c26304aa029c417407b831200ac5fe8b971a5d01ce07f86ef07120c4404d40719c7637ac701406b81c2042441340659b962dc202ac349021e028c6e5404587ba375a009c013000a01141018065162a16a458f4045800a011402a80658056062469281ed044d015602281b1000a266c4cf822d1856013458c812703ca0d241888c2f162d01160d88005129e286c1168137185604d4026866b04b1004e009800508c600fc00285a91476011417c843703e22e1a022c31105262e1a009c005007e13a40098463008a0154188831f028a02a404f846306ae00fc1dd8215181630b408d82fa80ab0114002846300260d5c01f836705f20bdc033843708ae01ec10a81f116e50116002801306ae00fc2128b79139627240d881cb059e323c6b18105020e2d74578831f00e60994058828c8027001401f805500ca0c7c6fe80a9028a0114021801300d5019600286ef16f201c45b84055800a01542318093062202a4032809f85262dca032c005007e0c7c0a2831108c60d446cb8bff015601940908363013d01966d0806481572d7c569834505750196032862b05262f0c320819115e902a60028a311b56365c1a2804914420b241194093800a0d4401f84e906ce0be417b80671c7e115c03d809316e22b441158b788127365c06a816d05ae16444e789df08420a1a03dca3112a20352038c1b10692087a02ac36100a901ae6d08af1023e2cc202ac005007e118c17b805507122dc45b983490362049c5184055800a00fc1a882f708c601ac0388b7100aa2dca038c005045a27744c3822b139901ae518894f12a2153202ac3490362049a01dc1bd03d500760218cfc800b0104002801d007601ac5a6815b15d214dc26e89b51366015466e8a2503fe057c59182d7031e0ae409e82c9033209f201dc0411696007402a81a319ba02645748b2304d62d2200ec07100822d3c02a816b144a2d2400e803b15d2041c07d8b528077010402a8b4d031e00141aa81131612086c0158226803b0154002803b003901c60208b4f00822d2c1a48a25008601c40988b4c80e301045a5810f069200145128055184e18bc361835509060c8c72f80f500760c2420e80fd01fe0fec0b8406b890601c2020c00506aa0154035807b02d607fc02084dd0a6e0a6c66e8d6d02be0b5c29b84dd01260254016818f063235ac312861d0ce22e840508107039635c2050cae5039606bc67b409584be253c5098a21027a0b2412a8199009a22fa049ca3513a22bd44498b35008604f408382c9039606bc722809182d2393a020c05500f60104035800506aa28dc5c1802d031e0c640c68d6b1636187c6fe81130c822f0c59b821115ed01ee035804100aa01ec26e85370346337404c8087008600b40488093031e0c640c6823919760a6458b409396f62bd41358b34812300b45b9817916e1021e5198a13144209ac518407b946e2df45c1802d02f101ae020800500aa120c29c832300d639f401d8e5f00f610740ac852b16ea2bdc5c581c9052101c603d815880d700141918c7f073636a400a805505fe0dac1b7819d199228dc5be80ff1d262dd2031c2f3016e304a026ce45146a062c50d404180aa010400e81b1009a05ac03181b10396135c08382030d2e35c45b9862b075e039468a406394261a5c57a404d85be135c0e5804d0d2e2bd412b8b7a809b284c12b8a32803b015401a80050a7236a424183231cbe077404f801d009a31fc20e84e509c601ac0b5807b074214ac0e481d3043a08942ae8cc501be03f4038818100c501c60858af080d7001472f805501ea03fc213404180d6015402081c680d70154002803b006a03c4030800d00e213a406b8087022a37f40498697163202dc079403b81e20c8c72f80f518fe10146a4402786923a44050400d86a202541e084dd01910016002805502d6009c0068055015200ec5ae8aed165a041c072812c807707fc1a8834500761374064815f075601ac048810701ca02ac134812f04aa2cea048c35109ba1b4c29b8ae9132604f45708bbd142501ae5788b31020e391c0718255035e07ca01dcaf716ea0da459b4027800a004402a400d800a0154008816b001a2d7457683af01ca041c0d881cb09ae0204515400d80aa05ac1a28049001a) (ReplayFast.packedGroup 6 0x140138025003a00440a1800b002e28e45a88d2506220c646aa8b8480430014012801d0022399c0008353004228e2002c027004a00740088143000a0d4426e8537029a35b46158cb903aa092c0cc83bf077a045c6d082d7030202540c4889a804f009400e835b06c2009c00284dd008a32e2013c025001600440a18017084a107400e8a3916fe2e340c48dcb045618c43178ad90ce2193c66e807f01420ac459c4025804a002c5184025803a0044005802b004a00141a884dd0a6e2724733820b16e62d7438a83171b850096012801100162de40c481cf06e631da012c00b16ed0076008814300162dd400b8b89000a28dc00e800b16ea00440a180171712001451b89d713aa0c7c7308c2f00ea2b5a00cce8b039e006200fc00b002d0046008801f007a002c012802716ed00f611a8004804f002c51889cb00ba143c63b862d0d32009c5b9838b0b322d245ae8cc1019d009e0058a311996037c0138b3119ba39245688af116f202e408382cf0275009e005853b0a1e075c0e18d8508ba399c5188c770c562f0c1a58043022605840d18af0804b332c0e180371b2e35346ca820903ae008c000853b0665008e51c8b3915b2039c57c401f8016007c4ea89d7146e2dd45b18d97166e008c1878b8880470d3401b800511820b542a0401f80162dd46cb8230803318bc36186310d8a0d2c2f58421021e27bc1a3401180222c6c0058b15029a003a008cb1b002200e400c8d7b162e267c0078b07012e0d4426e82c91582075450d80c504562bea00cc00b16290046002800f80162c5400b8b1c8017002c0088a390022002c00c8b89001e2c740c4802b19a6072c1138b651bb210dc46080a8803300640058011003e2be40078b1d13b2276c0d1801b00432e645b2401f801600440078b1d0312010c0728107003e008459c401f820e03941d7800b003200440078b1d19ba2e240dd84d703960202008c019006a0f3c0028351002201f426e85371cce33746b6801f03fe057c16b80950086008c17e814511e224046498504804700441e7801919ba0014733807d001e00941058993135237cc01140258022006466e80051cce01f40078aed165a0134011c0e5020e00861648024803f0d4400884dd01920eac0028e670a6e006403e83cf032e155c0a4831f18ea17a40108055003e2d7a010c0190022337403e83cf010d007e008853706a2137400c800500fa065c0a483111b42057423c852d03920cbc33580c9079e155c733831f18ea17a41d58cdd001e01545998b171c8a04e2008c005002600640078b1b13aa004406c8a37003b2e645b14011802600144ea8019006a07fc01e8b8313ae003c51b819900220be46eb8b8b18da0adc2c08c7d022210b457b83af01ca041c43a812f01fa19341348b370e0a1bca008c043002600144ea801903fe00f45c1800f16360c4418f843300222d8c30e8e7315ed0066005800f079e00640098005003a02340518a3716362d8c02182e1068a01e200ec019000a00e41a883cf09ba09cc29b80c90446150411b89008033002c51c8ad90172003c0798b1c8017002c0078019003a31dc3158bc31b262b845848039003e399c0a58b1906262c1a00fcc770c562f0c6c98bf9001e0f3c58d81b1013500761578019001e286c512831b1cce28d200cc50f03ae073c00783cf05d6006400e8a1b14260c6c0d18a350722283c29d837711ed007650d86dd146d0066175850f03ae13640e7834b001e31dc013862b1786364c58b8ae10032068c0348b1a80330bac1e7833107220acc05f8846801f0074010800f1bfa007c0118ae914262b941c58c7701de0b241688af50c5618c457b853b08ba1a0c33881c31b0a02842e081af030e0062011c01f0017073c1a584d90015007e0078dfd0042001400e8af9167209ac5bf834f003e070c100825f03ae0c0200fc021000a007457c800f1bfa2ce40838a390086047c5c4400f80420f3c1c88005003a02fc011800f15d22aec5098ae70172073c00f400f8046041c00780070199003e011834b19c6003c06b40238042001400e80a915b228e40378af8804300741e780410042008c287801301462bdc08c8a3680470f3c00e80410042118c0678023009202ec57a815315d9012656c8a3902322be2010c463006e070c6658235196211a4652810306c20d641b18d51111a14341bf829d05460dac0b7813f03b200842f882808083118c020805d046a1bac6588cc10622276c4e98bb31381010600e8dfd00920224077801308c60b241688a39170a010457c408980262ce405d8ae4809337f4231801d079e2cdc5c18af711a628dc1648041831e041c0218025839606bc048402395ae2e240448a36803b392400e811b004a008c0028b230152075c3c482c9035e0b441698b4f017a332c1b282c71449008e00e8e490092118c1e781cb0046004c0d881d7019e02fc0208365068a027c09381531471027e56a80b91469008e0e5846300462b5459a8b83035e070c11a81d7017e28d405c883c80470f3c01180cf013e2ce40588b2c813f06bc1178b6316ca32c43548daa8047072c287823501462cdc51b802300520b240d78043031e35bc029404988c6392400e811b199602fc0e58049166e28dc0118b83059220ac0c7883117a620a2024c01d0396118c724811b006e0f3c00981d7019e0b3402083450092)) (q (ReplayFast.packedGroup 6 0x143c002850f03ae0b5c0c088d711d60d8c4738319035e021a022c50f03ae00f40e6804505ae02fc0c0813f108501160e680451996037c020850f03ae00f400d8d9700a6117429d850d193e170414e8de90152049c05c868f06ee0c446aa841d0186191c167813680a7073428781d7007a006c04d80b9008e02fc12740478632015a022cccb0082006c1758e4901f20e440e6850f03ae01140d7808c808b236c04d83770015006e01e80410a1e011c66e826f03ae006c3c48081020e06bc62c825500d223541a7820104bd006e020850f1cce011400d8052808b399c01a806100ba330465284690326023a00dc31b1cce143c05680bb00360112023c04700c612440cc818f0a1e075c0e6831b015e02e405f883880a7075c0294063808e010428781d700fe399c029c1991c8a02cc58c81ad1159011e2878047017e014c733805680a7075c1638789009a14ec4254047829e0344375807e808b02d458c814f0089010601e80411b2604d433581cd035606240f181c5030101060e180b0800f001c029403181ae01c4023810d04c601ec0588c891bfa037c01880410146041c03c80b9075e171421182cf18a9010604d80b906ee0914007403189aa01d407d806300820b7c018812300da0ddc713810b0876110406e86b9068618e4042407b9c9202c2023c071028601ec3068437036207345d886e70ce630340234143837e37f42318039047a118c02b803d08c604342878143079e0ce40684143862e0a52038c10d00e20232086c03d0016035c08680b080f70c4403d410d9b2e0234164810d017e04fc04d80eb029603e40a1414b85ae20c2086cd97011a04340a1ce010271035e5dc803c80f7052c14a8143063e035c02281bb087a01ec370414b80ae0c940a1c07f0d2202c2041cc97004d014e0d98da28013035427181d4800707ec075802f0372062405c80070006054431d80090c46014a003c0b90cae196431d86250106001c7434141883e339c08482ca814f029c6ff4005800a0c0a09fc00503f904ee0028174827300145334137800a29ba098c005141504be0028a68825b001454a4127800a297208fc00514b1046e002895c8233001452a4115800a2922089c005149904460028a8a821f00145304107800a298a07ec00514d903ee00289f881e7001453240f1800a257a074c00514bd039e0028a6a81b7001454340d9800a294206bc005140103460028a9a819f00144b640cd800a2812062c00513f903060028a72817700144b040b7800a29c205ac00513f502c60028a76815f001452540ad800a258a054c0051561028e0028a4e8143001452b409f800a296a04dc00514a502560028aa881230014557408d800a2a12044c0051505021e0028a8881030014540407f800a2a3203cc005153101d600289fe80e7001454e406f800a281a034c005152101960028aac80c700144fb4057800a2a9202ac0051411013e0028ab4809b00145494049800a29f2023c00514fd01160028a748087001453c4041800a283201ec005140500ae0028a8e804f001453d4025800a2592011c005129100860028974803f00144b8401d800a25ca00cc00512dd005e13f8c98802700145514011800a2a9a007c0051555002e55080058016003c002801316ee00445988a31008631dc45c862d162a2ff46fe8c891c922b4406f8af1005202e46678107023218d4029813b16920bb40f080fa8023003c002801300162ddc0e7834b186a19ac5d08bcb1461003e00780190016005c6cb81cf000a0044274801f18ee18c43388c3516660c8400e401f801e0004248800b002e365c0028a21008e289200ec00b001e007405f8019002e365c01381cf000a0004248801303ae03440238a2115ca02e40d883650181007600780190016073c00280010922005c6cb801109d20afc0688047009e2cca007c005002600740078d9716720b240de81cb03ae007c0aa8af8803f0014009801d001e365c0088b7f09d20b6a00ec0050026007407f80f90202008a00ec0050376004c0088b7f069e0eec06484d306e2312c2e08375147200740548389186e03ca00ec44309ea0bca008c00500260d24008801d0086007c07f8d4d021e06ac613862b0c5a194c3458bfd00420094007818900ae00ac039805300c62d42012c005002600441fb801f0116008457c810f003a010c6cb811f16710086008801f1a9a06ac1fb808b021e00741a480050016006400b80251b2e2c8c0108ae4803f004400e83f7000a004c0058b7700ca073c45c8631162a19c46fe8c351661007600e800b1462001400980191471007600883f7000a004c0058a31144a28e4045832905810066005801708c60002008c01d003e0014009803d001e365c0878349000a004400c846e807b050c00f800b002e0072008c1810021007600e8005002628e41158b8c803f0014009800b16ee0074002801300163a2c0e78631003e19c45788c35166200f472488b9001d00f600e800500163a2c0e7862b003e2f0c50a8e49036a2872012c2c90021007e03682c2803b002c568801d003e365c0128027800a2b1c0008ac50922011a00fc0050026007c56c4025800a13a42318001014500861da8194803b00140098ad88023073c6cd400580420d74012801d066a092c0c0833f000a00440a1800b002e28e459c8043031206e472740218042) (q (ReplayFast.packedGroup 6 0x74011802500ce10dc001835106c600ac013809b0026007c0088c2d077e0f040528139016206ec0c5811d0079009e00e8003004a0d8c015802300ce15ec013402b87020adc01f82f6804f0d4400f8c1f19720f846eb4025804600942718003003a0d441b382f506760fb467784e51b2e1992012c02306a2005400d8032802b000c00a801d063e313c22b803f0a82008c1a889050032035200ac01d063e006c01183511bae009400a804b05f2327463e848506110096482830b061a394c24280d4803b026c00e8023879e043404a401d807a02e405f807f0036004c00e81171b4204e407088270202014c046401d807a02e41a881d509ba004401e800f0c8a108402b820f0a720c5416e80d11b2e09b200dc007003a006c03f401d87760d3c06484e303fe10940018c0b00720b6461680d51896240408086648037006c21283bb007a001c0ff80bf027e058c311864f003a037c07c810100be097c16b834f030204ac41f8851020a10640a3819f1085007601e813f0036058c30f868b062a00b46868c4a8037001c212801b1cbe034200dc05700060044322803c802f10dc0b94007812a00c40018010800b06c426b838318f5000e002804109ba0d4429b8d6d01920eac00e801701a607541e583c9000e000c06280251666036c040813d083e03b45f3827904c20c540438437024a0222003c04106a2137406480170792075429b800500ee055c01c804106a21374064801707920f2c29b8d6d120215040a28452800701041a884dd0192005c1e483cb003601041a884dd002e07540028003019a0114021400385920014075804109ba005c0698003016a009c06080830172107c5e24003800a00bc0fd8003000e01d2001c1b9000a07ec164804106a21374064801707920f2c06985371ada0ddc028800300aa008c0378bdf02f5005e00e804106a21374002802b025200dc00b80c5021e036c0248080806f0104002807704e5005e002804106a20074015807709ba04a40818ccb006e03ac0fd805901f6033403682c90372095400b4059800a01041a8801d005601dc26e81290206332c01b804583f600bc003c189000d00de03b80b501d202dc05c80e10592024c05e80a6805700740208537000a01dc0158037199632f402280b501d2009c05b80538172077a022c11700ee011407581fb10d202fc41682a6808b045c0878b3301c2042443740378056045c00e80410a6e13740028077175239b402280bf016200dc062810f166602e40354037822e03ac0fd8da110d100ae00e8041000a01dc1048102803b01740308037008207145d484370a6e35642e985d909ba092c1a88d6d000a02e4015805302be00740be8bdf085a011c29681c90d1e010c0548a3d00b20b3c0f4401d81e2048c00e405380ba00ac1758061000a02e401b8041038a2ea421b85371ab21374125835101920eac14f82470952052420e827b00a501760208537038a35642ec8ba906a213740648d6d01a63234628842d053d00ae0208537038a35642e98ba909ba092c1a880c91ada017400e802b041a3174031405d8082001403b805d04e601fa02ec061008214dc0e28d590ba6137412583510192001462e805d00c701040e28ba90072150411b4061808207145d484370a6e35642e985c109ba092c1a880c9075635b400280cd004603b412e8075007208341208283046d00de02081c5175210dc29b8d590b821374125835101920eac6b68005199600dc30b8235047a03dc06f828f00c201d412e80cc80c302e4029825d00bb041c0a0806880a701940548251025d012634780c30622387402340458a6e13740e281c3195a32f42824005808a01041a884dd0a6e35b400281290402056c0af8119003a04bc09e8cdd0086036c0dc82c901c60a2412a82d711c501160228005800a004a022c041079e01141398cdd018e006429b84dd02be0d441008d6d11e215740cd8504808b0114020853709ba057c0ad8351040235b404d81390032337406582d7011a0b2402f80a6808b010426e815f06a2080400d807f008a011c01e40458162349c02b401b86a2137429b8d6d00ba04f2002c005012a006c04d807f09ba0d4406483f700fa14dc6b680970aae0a5c0cb8149063e31d401a81450b6e08dc0d0401b8036011429b835109ba0fdc0298119041207541258115022e044c14480e30091014e66e82eb07ee01c4030806300fa0bac071805280e30fdc03e811719ba14dc1a884dd1ab2353406d812f0592042404e81f680c30fdc66e806100c7026406d406180be14dc1a88cdd00fa0a241fb81170092014e04c812e80930424171404587ee0014048809f1a9a337404580ff0386044408b80fd009204c416480e30212062443688dd10c9006e002809507ee107c022801b0136337426e8351019214dc1fb807d022e08ec06282c901f6031414482551152229c2008182808b03bc0728045027601f4089404589ba0d4406485371ada071466e8d591752046c08a81a70af610b4628401b805a107c26e8351019214dc1d683f70036071466e88cf062a0c6406c82750141006e04d841f008201f400d4041800a025200dc13904860232002c005039a02c401e80050a1e075c0208189035a22b40cc853b11bd0016020803d003601141378cdd000a11740468bbf0b76143c0eb81cd035e235412a8138800b) (ReplayFast.packedGroup 4 0x300120014003800b1cba30c4377803d00ae0a846a680011b42045c1b18c53031e227a004c005002201fc005800701fe043401e8095005a05ac00680130272002406880f500ae011c2634009876a001c16f8c79068202c46fe820701190006003800102d60252002c0070022002402b80150162118c0908139000a003a00ac007007a00d40c481bb002a32140074015886e110c26f807e8013004401e800909e202c2004c007007a063c6fe808d059200ec6f5854e800f0024005803d000e026c05c80ed017e000c00c4007813603b401e80b9000e14dc0088015001e091409983750c9a24043828bf9002d00560038537007a006c00e80b901da007c0ed812d00f200540998d1f1c09007e076804d1706013c1bb8244803b001c29b803d0036028408f86450145005600a812c8037000c05f80070a7200f404d80ed017200660078177002100562e28078801300740118351001230ac192801902cd002602b8025002a007401e801b004600e448081450136007c1ba8351019e01cc004863f01e5007e014837506a21c5430f805b0042007c31f800902710086014837506a200840048cd901cd009601280390039009600e80250156007401183510032007c2a640258036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20733 : (runProg 6 (evenMask 217) (s20733,get4 s20733 0) p20733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h38 h44 h56 h70 h72 h80 h85 h102 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u72 (R u70 Z383 70) 72) 104)
  have u68 := (R u104 (R u72 (R u70 Z392 70) 72) 104)
  have u88 := (R u104 (R u72 (R u70 Z395 70) 72) 104)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s20733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4660 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1331,(R (R Z6739 u68 68) u71 71),Z1331,Z1331⟩,Z2411,Z3271⟩,⟨⟨Z478,Z5106,Z478,Z478⟩,⟨Z1526,(R Z7118 u71 71),Z1526,Z1526⟩,Z2621,Z3598⟩,⟨⟨(R u70 Z717 70),Z5599,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1773,(R Z7387 u128 128),Z1773,Z1773⟩,Z2794,Z3858⟩,⟨⟨(R u91 Z977 91),Z6194,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2148,(R (R (R Z7826 u44 44) u108 108) u128 128),Z2148,Z2148⟩,(R u121 Z2980 121),(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1385 91),(R (R (R Z6832 u44 44) u68 68) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u16 Z2445 16),Z3353⟩,⟨⟨(R u27 Z522 27),Z5208,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1544,(R (R (R Z7152 u44 44) u71 71) u108 108),Z1544,Z1544⟩,Z2662,Z3656⟩,⟨⟨(R u16 Z783 16),(R Z5749 u56 56),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1847,Z7688,Z1847,Z1847⟩,Z2843,Z4088⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6390,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2207,(R (R Z3101 u108 108) u128 128),Z4428⟩⟩,⟨⟨⟨Z88,Z4957,Z88,Z88⟩,⟨(R u91 Z1421 91),(R Z6878 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2558,Z3443⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z5367,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1596 91),(R (R Z7208 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2690,Z3750⟩,⟨⟨(R Z878 u85 85),Z5851,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1969 37),Z7735,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2917 57),Z4184⟩,⟨⟨Z1139,(R (R Z6576 u44 44) u108 108),Z1139,Z1139⟩,(R u101 Z2311 101),Z3158,Z4516⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),(R Z5038 u56 56),(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨(R Z1499 u85 85),(R Z7057 u71 71),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2582,Z3519⟩,⟨⟨(R u16 Z672 16),Z5428,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7313 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u101 Z2734 101),Z3813⟩,⟨⟨Z921,(R Z6114 u71 71),Z921,Z921⟩,⟨(R u104 (R u72 Z2055 72) 104),(R (R Z7778 u44 44) u108 108),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,(R u57 Z2947 57),Z4280⟩,⟨⟨(R u24 Z1212 24),Z6666,(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2361,(R Z3206 u128 128),Z4580⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4676,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1355,(R (R Z6744 u68 68) u71 71),Z1355,Z1355⟩,Z2417,Z3280⟩,⟨⟨Z484,(R Z5111 u56 56),Z484,Z484⟩,⟨Z1530,(R Z7124 u71 71),Z1530,Z1530⟩,Z2641,Z3632⟩,⟨⟨(R u16 Z728 16),Z5636,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1812,(R (R Z7524 u44 44) u108 108),Z1812,Z1812⟩,(R Z2803 u102 102),Z3866⟩,⟨⟨(R u24 Z1001 24),(R Z6229 u128 128),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2161,(R (R Z7830 u44 44) u108 108),Z2161,Z2161⟩,(R u57 (R u27 Z3012 27) 57),Z4380⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4905,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z1390 91),(R Z6845 u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u57 Z2490 57),Z3382⟩,⟨⟨(R u91 Z546 91),Z5251,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1549,(R (R (R Z7156 u44 44) u71 71) u108 108),Z1549,Z1549⟩,Z2676,Z3670⟩,⟨⟨(R u16 Z796 16),Z5767,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u37 Z1879 37),Z7695,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2853,Z4116⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z6506 u44 44) u108 108),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,Z2222,(R u57 Z3110 57),Z4452⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4972,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1426 91),(R Z7037 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2564,Z3449⟩,⟨⟨Z634,Z5381,Z634,Z634⟩,⟨(R u24 (R u16 Z1620 16) 24),Z7251,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,Z2694,Z3763⟩,⟨⟨Z896,(R (R Z5958 u68 68) u71 71),Z896,Z896⟩,⟨(R u37 Z1973 37),(R (R Z7748 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2932 121),Z4204⟩,⟨⟨Z1148,(R (R Z6630 u44 44) u108 108),Z1148,Z1148⟩,(R u101 Z2320 101),Z3174,Z4532⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z5060,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1503,(R Z7062 u71 71),Z1503,Z1503⟩,Z2586,Z3525⟩,⟨⟨Z678,Z5536,Z678,Z678⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7355 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2753,Z3818⟩,⟨⟨Z931,(R Z6130 u71 71),Z931,Z931⟩,⟨(R u57 Z2067 57),(R Z7786 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2952 57),(R Z4300 u56 56)⟩,⟨⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z6698 u128 128),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,Z2371,Z3211,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z1377 27),(R (R Z6763 u68 68) u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2427,Z3321⟩,⟨⟨Z506,Z5146,Z506,Z506⟩,⟨Z1535,(R Z7132 u71 71),Z1535,Z1535⟩,Z2647,Z3639⟩,⟨⟨Z739,Z5691,Z739,Z739⟩,⟨Z1818,Z7537,Z1818,Z1818⟩,Z2824,Z3877⟩,⟨⟨Z1013,(R (R Z6265 u44 44) u108 108),Z1013,Z1013⟩,(R Z2165 u108 108),(R u121 (R u91 Z3038 91) 121),Z4396⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4910,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1394,(R (R (R Z6863 u44 44) u68 68) u108 108),Z1394,Z1394⟩,(R u121 Z2529 121),Z3388⟩,⟨⟨(R u91 Z555 91),Z5329,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1572 27),(R (R Z7162 u71 71) u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2681,Z3716⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5778,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u101 Z1894 101),(R (R Z7712 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2857,Z4140⟩,⟨⟨(R u24 (R u21 Z1099 21) 24),Z6536,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,(R u37 Z2287 37),(R u121 Z3137 121),Z4468⟩⟩,⟨⟨⟨Z161,Z4991,Z161,Z161⟩,⟨(R u91 Z1430 91),(R Z7044 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2570,Z3488⟩,⟨⟨(R Z643 u5 5),Z5407,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7272 u44 44) u108 108),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2698,Z3783⟩,⟨⟨Z904,(R (R (R Z6004 u44 44) u68 68) u108 108),Z904,Z904⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z7752 u44 44) u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u121 Z2939 121),Z4232⟩,⟨⟨(R u21 Z1164 21),(R (R Z6638 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2341,Z3192,Z4548⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5076,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1507,(R Z7084 u71 71),Z1507,Z1507⟩,Z2590,Z3550⟩,⟨⟨(R u70 Z702 70),Z5546,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1735 u38 38),(R (R Z7377 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R Z2776 u38 38) u56 56),Z3824⟩,⟨⟨Z935,(R (R (R Z6144 u44 44) u71 71) u108 108),Z935,Z935⟩,⟨(R u121 Z2106 121),(R (R Z7818 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2956 57),Z4320⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z6706 u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2379 u102 102),(R Z3258 u128 128),Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1381 91),(R Z6796 u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2432,Z3339⟩,⟨⟨Z510,Z5184,Z510,Z510⟩,⟨Z1540,(R (R Z7136 u71 71) u128 128),Z1540,Z1540⟩,Z2655,Z3645⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z5736,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1834,(R (R Z7548 u44 44) u108 108),Z1834,Z1834⟩,Z2837,Z4060⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z6373 u44 44) u108 108),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,(R Z2169 u108 108),Z3074,Z4412⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4938,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z1398 27),(R (R (R Z6867 u44 44) u68 68) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2547,Z3415⟩,⟨⟨(R u16 Z576 16),Z5337,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1586 91),Z7178,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2686,Z3745⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5788,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1899 101),(R (R Z7716 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u104 Z2891 104),Z4164⟩,⟨⟨(R u24 Z1106 24),Z6556,(R u24 Z1106 24),(R u24 Z1106 24)⟩,(R u37 Z2296 37),(R u121 Z3144 121),Z4492⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5017 u56 56),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1494 u85 85),(R Z7050 u71 71),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2578,Z3495⟩,⟨⟨(R Z668 u69 69),Z5421,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z7276 u44 44) u108 108),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u37 (R u21 Z2716 21) 37),Z3789⟩,⟨⟨Z913,(R Z6022 u68 68),Z913,Z913⟩,⟨(R u104 (R u72 Z2044 72) 104),Z7759,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,(R u121 Z2943 121),Z4264⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R Z6646 u44 44) u108 108),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,(R Z2354 u38 38),Z3202,Z4564⟩⟩,⟨⟨⟨Z462,Z5085,Z462,Z462⟩,⟨Z1513,(R Z7089 u71 71),Z1513,Z1513⟩,Z2594,Z3568⟩,⟨⟨(R u70 Z706 70),Z5572,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1761 u102 102),(R (R Z7381 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2780,Z3839⟩,⟨⟨(R u91 Z964 91),(R Z6158 u71 71),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z2138 u44 44),(R (R (R Z7822 u44 44) u108 108) u128 128),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2976 121),Z4336⟩,⟨⟨Z1307,(R (R Z6732 u68 68) u71 71),Z1307,Z1307⟩,Z2392,Z3265,(R Z4636 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4664,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1344,(R (R (R (R Z6741 u44 44) u68 68) u71 71) u108 108),Z1344,Z1344⟩,Z2414,Z3274⟩,⟨⟨Z480,Z5107,Z480,Z480⟩,⟨Z1527,(R Z7119 u71 71),Z1527,Z1527⟩,Z2626,Z3599⟩,⟨⟨(R Z720 u80 80),Z5601,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1775,Z7512,Z1775,Z1775⟩,Z2797,Z3859⟩,⟨⟨(R u91 Z980 91),Z6196,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2150,(R (R Z7827 u44 44) u108 108),Z2150,Z2150⟩,(R u121 Z2981 121),Z4360⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4728,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1387 91),(R Z6835 u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u16 Z2451 16),Z3355⟩,⟨⟨(R u27 Z531 27),Z5211,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1545,(R (R (R Z7153 u44 44) u71 71) u108 108),Z1545,Z1545⟩,Z2663,Z3663⟩,⟨⟨(R u16 Z784 16),Z5750,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u104 Z1850 104),(R (R Z7690 u44 44) u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2845,Z4100⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6394,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R Z2219 u108 108),(R Z3102 u108 108),Z4432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4968,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1423 91),(R (R Z6880 u68 68) u128 128),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2560,Z3445⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z5376,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1597 91),Z7238,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2691,Z3754⟩,⟨⟨Z883,Z5852,Z883,Z883⟩,⟨(R u37 Z1970 37),Z7736,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2926 57),Z4188⟩,⟨⟨(R u70 Z1140 70),Z6588,(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u101 Z2313 101),Z3160,Z4520⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z5052 u56 56),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1500,(R Z7058 u71 71),Z1500,Z1500⟩,Z2583,Z3521⟩,⟨⟨(R u16 Z674 16),Z5443,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7343,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u101 Z2738 101),Z3814⟩,⟨⟨Z922,(R Z6116 u71 71),Z922,Z922⟩,⟨(R u104 (R u72 Z2056 72) 104),(R (R Z7779 u44 44) u108 108),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,(R u57 Z2948 57),Z4288⟩,⟨⟨(R u24 (R Z1222 u8 8) 24),Z6682,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,Z2365,(R Z3207 u128 128),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4680 u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1356,(R (R Z6746 u68 68) u71 71),Z1356,Z1356⟩,Z2418,Z3283⟩,⟨⟨Z485,Z5116,Z485,Z485⟩,⟨Z1531,(R Z7126 u71 71),Z1531,Z1531⟩,Z2642,Z3633⟩,⟨⟨(R u16 Z729 16),Z5656,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1813,Z7525,Z1813,Z1813⟩,(R Z2804 u102 102),Z3868⟩,⟨⟨(R u24 Z1002 24),(R Z6231 u128 128),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2162,(R (R (R Z7831 u44 44) u108 108) u128 128),Z2162,Z2162⟩,(R u57 (R u27 Z3014 27) 57),Z4384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4907,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1391 91),(R (R (R Z6849 u44 44) u68 68) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u57 Z2493 57),Z3384⟩,⟨⟨(R u91 Z548 91),Z5276,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1551,(R (R (R (R Z7157 u44 44) u71 71) u108 108) u128 128),Z1551,Z1551⟩,Z2678,Z3708⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5773,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u37 Z1880 37),(R Z7696 u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2854,Z4120⟩,⟨⟨Z1095,(R (R Z6507 u44 44) u108 108),Z1095,Z1095⟩,Z2276,(R u57 Z3112 57),(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4975 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1427 91),(R Z7039 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2565,Z3469⟩,⟨⟨(R Z639 u5 5),Z5397,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u24 Z1621 24),Z7254,(R u24 Z1621 24),(R u24 Z1621 24)⟩,Z2695,Z3775⟩,⟨⟨Z898,(R Z5974 u68 68),Z898,Z898⟩,⟨(R u37 Z1974 37),(R (R Z7749 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2933 121),Z4212⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),(R (R Z6632 u44 44) u108 108),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,(R u101 Z2322 101),Z3178,Z4536⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5061,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1504,(R Z7063 u71 71),Z1504,Z1504⟩,Z2587,Z3545⟩,⟨⟨(R u16 Z683 16),(R Z5538 u56 56),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1712,Z7356,Z1712,Z1712⟩,Z2758,Z3820⟩,⟨⟨Z932,(R Z6134 u71 71),Z932,Z932⟩,⟨(R u121 Z2093 121),Z7791,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2953 57),Z4304⟩,⟨⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z6700 u128 128),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,Z2374,Z3219,Z4600⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4696 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z1378 91),(R (R (R Z6772 u44 44) u68 68) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2428,Z3322⟩,⟨⟨Z507,Z5152,Z507,Z507⟩,⟨Z1537,(R Z7133 u71 71),Z1537,Z1537⟩,Z2649,Z3641⟩,⟨⟨Z766,Z5716,Z766,Z766⟩,⟨Z1821,(R Z7538 u128 128),Z1821,Z1821⟩,(R Z2829 u56 56),Z3881⟩,⟨⟨Z1030,(R (R Z6266 u44 44) u108 108),Z1030,Z1030⟩,(R Z2166 u108 108),(R u121 (R u91 Z3040 91) 121),Z4400⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4912,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1395 27),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2532 121),Z3390⟩,⟨⟨(R u91 Z557 91),Z5333,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1580 91),(R Z7168 u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2682,Z3721⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5780,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 Z1895 101),(R (R Z7713 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2858,Z4144⟩,⟨⟨(R u21 Z1100 21),(R (R Z6542 u44 44) u108 108),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u37 Z2290 37),(R u121 Z3138 121),Z4472⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5003,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1447,(R (R (R Z7046 u44 44) u71 71) u108 108),Z1447,Z1447⟩,Z2573,Z3489⟩,⟨⟨(R Z644 u5 5),Z5409,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z7273 u44 44) u108 108),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,Z2700,Z3784⟩,⟨⟨Z906,(R Z6014 u68 68),Z906,Z906⟩,⟨(R u101 Z1995 101),(R (R (R Z7753 u44 44) u108 108) u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2940 121),(R Z4240 u56 56)⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R Z6640 u44 44) u108 108),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,Z2348,Z3193,Z4552⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5077,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,(R Z7085 u71 71),Z1510,Z1510⟩,Z2591,Z3551⟩,⟨⟨Z703,Z5548,Z703,Z703⟩,⟨(R Z1737 u38 38),(R (R Z7378 u44 44) u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2777 u38 38) u56 56),Z3830⟩,⟨⟨(R u27 Z941 27),(R Z6146 u71 71),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2112,(R (R Z7819 u44 44) u108 108),Z2112,Z2112⟩,(R u121 Z2973 121),Z4324⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z6710 u128 128),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R Z2380 u102 102),(R Z3259 u128 128),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4712 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1382 91),(R (R (R Z6799 u44 44) u68 68) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2434,Z3341⟩,⟨⟨Z511,Z5197,Z511,Z511⟩,⟨Z1541,(R (R (R Z7138 u44 44) u71 71) u108 108),Z1541,Z1541⟩,Z2656,Z3649⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z5737,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z7549 u44 44) u108 108),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,Z2839,Z4072⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R (R Z6374 u44 44) u108 108),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,Z2170,(R Z3076 u44 44),Z4416⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4942,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z1400 27),(R (R (R (R Z6868 u44 44) u68 68) u108 108) u128 128),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2553,Z3417⟩,⟨⟨(R u16 Z577 16),Z5339,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1590 91),(R (R Z7181 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2687,Z3746⟩,⟨⟨(R u65 Z859 65),(R Z5847 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1901 101),(R (R (R Z7717 u44 44) u108 108) u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u104 Z2897 104),Z4168⟩,⟨⟨(R u24 Z1108 24),Z6562,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u101 Z2304 101),(R u121 Z3149 121),(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5020,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1495 u85 85),(R Z7051 u71 71),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2579,Z3496⟩,⟨⟨(R Z669 u69 69),Z5422,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z7277 u44 44) u108 108) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u37 (R u21 Z2720 21) 37),Z3792⟩,⟨⟨Z914,(R (R Z6026 u68 68) u128 128),Z914,Z914⟩,⟨(R u104 (R u72 Z2046 72) 104),Z7764,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,(R u121 Z2944 121),Z4268⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R (R Z6648 u44 44) u108 108),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,(R Z2355 u38 38),Z3203,Z4568⟩⟩,⟨⟨⟨Z471,Z5102,Z471,Z471⟩,⟨Z1518,(R Z7090 u71 71),Z1518,Z1518⟩,Z2600,Z3569⟩,⟨⟨Z707,Z5574,Z707,Z707⟩,⟨(R Z1763 u102 102),(R (R (R Z7382 u44 44) u108 108) u128 128),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2784,Z3840⟩,⟨⟨(R u91 Z967 91),(R Z6162 u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2139 u44 44),(R (R Z7823 u44 44) u108 108),(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u121 Z2977 121),Z4344⟩,⟨⟨Z1324,(R (R Z6734 u68 68) u71 71),Z1324,Z1324⟩,Z2404,Z3267,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4668,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1351,(R (R Z6742 u68 68) u71 71),Z1351,Z1351⟩,Z2415,Z3276⟩,⟨⟨Z481,Z5109,Z481,Z481⟩,⟨Z1528,(R (R (R Z7121 u44 44) u71 71) u108 108),Z1528,Z1528⟩,Z2632,Z3604⟩,⟨⟨Z724,Z5606,Z724,Z724⟩,⟨Z1787,Z7513,Z1787,Z1787⟩,(R Z2800 u102 102),Z3861⟩,⟨⟨(R u91 Z982 91),(R (R Z6205 u44 44) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2152,(R (R Z7828 u44 44) u108 108),Z2152,Z2152⟩,(R u121 Z2982 121),Z4364⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4732,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1388 91),(R (R (R Z6841 u44 44) u68 68) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u104 Z2463 104),Z3357⟩,⟨⟨(R u91 Z541 91),Z5229,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1546,(R (R (R Z7154 u44 44) u71 71) u108 108),Z1546,Z1546⟩,Z2667,Z3666⟩,⟨⟨(R u16 Z789 16),Z5752,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u104 Z1856 104),Z7691,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2847,(R Z4108 u56 56)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z6398 u128 128),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R Z2220 u108 108),(R (R Z3103 u108 108) u128 128),Z4436⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4969,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1424 91),(R (R Z6882 u68 68) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2562,Z3446⟩,⟨⟨Z621,Z5377,Z621,Z621⟩,⟨(R u91 Z1598 91),(R (R Z7241 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2692,Z3756⟩,⟨⟨Z892,Z5854,Z892,Z892⟩,⟨(R u37 Z1971 37),Z7737,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2929 57),Z4192⟩,⟨⟨(R u70 Z1141 70),Z6590,(R u70 Z1141 70),(R u70 Z1141 70)⟩,(R u101 Z2316 101),Z3172,Z4524⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z5057,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1501,(R Z7059 u71 71),Z1501,Z1501⟩,Z2584,Z3522⟩,⟨⟨(R u16 Z675 16),Z5472,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7346 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2740 101),Z3816⟩,⟨⟨Z927,(R Z6126 u71 71),Z927,Z927⟩,⟨(R u104 (R u72 Z2057 72) 104),(R (R Z7780 u44 44) u108 108),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,(R u57 Z2950 57),Z4292⟩,⟨⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z6690,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,Z2367,(R Z3208 u128 128),Z4588⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4684,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1357,(R (R (R Z6747 u68 68) u71 71) u128 128),Z1357,Z1357⟩,Z2420,Z3318⟩,⟨⟨Z501,Z5127,Z501,Z501⟩,⟨Z1533,(R (R (R Z7130 u44 44) u71 71) u108 108),Z1533,Z1533⟩,Z2644,Z3635⟩,⟨⟨(R u16 Z732 16),Z5661,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1814,Z7528,Z1814,Z1814⟩,(R Z2805 u102 102),Z3873⟩,⟨⟨Z1005,Z6250,Z1005,Z1005⟩,⟨Z2163,(R (R (R Z7832 u44 44) u108 108) u128 128),Z2163,Z2163⟩,(R u57 (R u27 Z3015 27) 57),Z4388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4908,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1392 91),(R Z6852 u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2516 121),Z3385⟩,⟨⟨(R u91 Z550 91),Z5313,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1559 27),(R Z7158 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2679,Z3712⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5774,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 Z1885 37),(R (R Z7698 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2855,Z4124⟩,⟨⟨(R u24 (R u21 Z1096 21) 24),Z6518,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,(R u37 Z2278 37),(R u121 Z3132 121),Z4460⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4978,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1428 91),(R Z7042 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2567,Z3470⟩,⟨⟨(R Z640 u5 5),Z5403,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u16 Z1622 16),(R (R Z7258 u44 44) u108 108),(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2696,Z3776⟩,⟨⟨Z901,(R Z5990 u68 68),Z901,Z901⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z7750 u44 44) u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z2934 121),Z4216⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),(R (R Z6634 u44 44) u108 108),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,Z2325,Z3181,(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5062,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1505,(R Z7066 u71 71),Z1505,Z1505⟩,Z2588,Z3546⟩,⟨⟨(R u16 Z684 16),Z5544,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1726,(R (R Z7363 u44 44) u108 108),Z1726,Z1726⟩,Z2771,Z3821⟩,⟨⟨Z933,(R Z6136 u71 71),Z933,Z933⟩,⟨(R u121 Z2096 121),(R Z7793 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2954 57),Z4308⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z6702,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2376 u102 102),Z3234,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4700,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1379 91),(R Z6773 u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2429,Z3326⟩,⟨⟨Z508,Z5154,Z508,Z508⟩,⟨Z1538,(R Z7134 u71 71),Z1538,Z1538⟩,Z2650,Z3642⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z5734 u56 56),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1822,(R (R Z7546 u44 44) u108 108),Z1822,Z1822⟩,(R Z2830 u56 56),Z3883⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z6362,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,(R Z2167 u108 108),(R u121 (R u91 Z3041 91) 121),Z4404⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4917 u56 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z1396 27),(R (R (R Z6865 u44 44) u68 68) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2537,Z3412⟩,⟨⟨(R u91 Z558 91),Z5334,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1584 91),(R (R Z7169 u71 71) u128 128),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2684,Z3742⟩,⟨⟨Z830,Z5782,Z830,Z830⟩,⟨(R u101 Z1896 101),(R (R Z7714 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2886,Z4148⟩,⟨⟨(R u21 Z1102 21),(R (R Z6544 u44 44) u108 108),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u37 Z2291 37),(R u121 Z3142 121),Z4476⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5008 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1455 21),(R Z7047 u71 71),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2574,Z3491⟩,⟨⟨(R Z665 u69 69),Z5419,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z7274 u44 44) u108 108),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u37 Z2703 37),Z3786⟩,⟨⟨Z909,(R Z6016 u68 68),Z909,Z909⟩,⟨(R u101 Z1996 101),Z7755,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2941 121),Z4256⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R (R Z6642 u44 44) u108 108),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R Z2351 u38 38),Z3194,Z4556⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5078,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1511,(R Z7086 u71 71),Z1511,Z1511⟩,Z2592,Z3563⟩,⟨⟨Z704,Z5550,Z704,Z704⟩,⟨Z1752,(R (R Z7379 u44 44) u108 108),Z1752,Z1752⟩,(R Z2778 u38 38),Z3833⟩,⟨⟨(R u27 Z945 27),(R Z6152 u71 71),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2117,(R (R Z7820 u44 44) u108 108),Z2117,Z2117⟩,(R u121 Z2974 121),Z4328⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z6712 u128 128),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R Z2381 u102 102),(R Z3260 u128 128),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4716 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1383 91),(R Z6800 u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2435,Z3351⟩,⟨⟨Z512,Z5198,Z512,Z512⟩,⟨Z1542,(R Z7140 u71 71),Z1542,Z1542⟩,Z2657,Z3651⟩,⟨⟨(R u16 Z778 16),(R Z5747 u56 56),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z7550 u44 44) u108 108),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,Z2840,Z4080⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R (R Z6375 u44 44) u108 108),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,Z2181,(R (R Z3099 u108 108) u128 128),Z4420⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4952,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1403 27),(R Z6870 u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2554,Z3420⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z5341,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u91 Z1591 91),(R Z7187 u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2688,Z3747⟩,⟨⟨(R u65 Z866 65),(R Z5849 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z7719,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,(R (R Z2907 u88 88) u128 128),(R Z4176 u56 56)⟩,⟨⟨(R u24 Z1110 24),Z6564,(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R u101 Z2307 101),(R u121 Z3150 121),Z4508⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z5022,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1496,(R (R Z7052 u71 71) u128 128),Z1496,Z1496⟩,Z2580,Z3512⟩,⟨⟨(R Z670 u69 69),Z5426,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1659,(R Z7282 u128 128),Z1659,Z1659⟩,(R u101 Z2729 101),Z3810⟩,⟨⟨Z916,(R Z6102 u71 71),Z916,Z916⟩,⟨(R u104 (R u72 Z2047 72) 104),(R (R Z7776 u44 44) u108 108),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,(R u121 Z2945 121),Z4272⟩,⟨⟨(R u24 Z1202 24),(R (R (R Z6650 u44 44) u108 108) u128 128),(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2356,Z3204,Z4572⟩⟩,⟨⟨⟨Z472,Z5104,Z472,Z472⟩,⟨Z1519,(R Z7093 u71 71),Z1519,Z1519⟩,Z2616,Z3570⟩,⟨⟨(R u70 Z714 70),Z5578,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1765,Z7384,Z1765,Z1765⟩,Z2790,Z3841⟩,⟨⟨(R u91 Z971 91),(R (R Z6166 u71 71) u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2140 u44 44),(R (R Z7824 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2978 121),Z4348⟩,⟨⟨Z1329,(R (R Z6737 u68 68) u71 71),Z1329,Z1329⟩,Z2406,Z3268,Z4652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1353,(R (R Z6743 u68 68) u71 71),Z1353,Z1353⟩,Z2416,Z3277⟩,⟨⟨Z482,Z5110,Z482,Z482⟩,⟨Z1529,(R Z7122 u71 71),Z1529,Z1529⟩,Z2639,Z3613⟩,⟨⟨(R u16 Z726 16),Z5616,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1788,(R (R Z7515 u44 44) u108 108),Z1788,Z1788⟩,(R Z2802 u102 102),Z3862⟩,⟨⟨Z989,(R (R Z6206 u44 44) u108 108),Z989,Z989⟩,⟨Z2160,(R (R (R Z7829 u44 44) u108 108) u128 128),Z2160,Z2160⟩,(R u57 (R u27 Z3003 27) 57),Z4372⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z1389 91),(R Z6844 u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R (R Z2484 u80 80) u108 108) u128 128),Z3359⟩,⟨⟨(R u91 Z544 91),Z5247,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1547,(R (R (R Z7155 u44 44) u71 71) u108 108),Z1547,Z1547⟩,Z2674,Z3668⟩,⟨⟨(R u16 Z793 16),Z5760,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1868 u68 68) u108 108),Z7693,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,Z2852,Z4112⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z6505 u44 44) u108 108),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R Z2221 u108 108),(R u57 Z3106 57),Z4448⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4970,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1425 91),(R (R Z6883 u68 68) u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2563,Z3447⟩,⟨⟨Z630,Z5379,Z630,Z630⟩,⟨Z1606,(R (R Z7250 u44 44) u108 108),Z1606,Z1606⟩,Z2693,Z3757⟩,⟨⟨Z894,(R Z5870 u56 56),Z894,Z894⟩,⟨(R u37 Z1972 37),Z7738,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2931 121),Z4200⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R Z6600 u128 128),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,(R u101 Z2317 101),Z3173,Z4528⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z5059,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1502,(R (R (R Z7061 u44 44) u71 71) u108 108),Z1502,Z1502⟩,Z2585,Z3524⟩,⟨⟨Z677,Z5532,Z677,Z677⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7349,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2748 u85 85),Z3817⟩,⟨⟨Z930,(R Z6128 u71 71),Z930,Z930⟩,⟨(R u104 (R Z2058 u102 102) 104),(R (R (R Z7781 u44 44) u108 108) u128 128),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,(R u57 Z2951 57),Z4296⟩,⟨⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z6694,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,Z2368,(R Z3210 u128 128),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4688,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1358,(R (R (R Z6757 u44 44) u68 68) u108 108),Z1358,Z1358⟩,Z2424,Z3320⟩,⟨⟨Z504,Z5139,Z504,Z504⟩,⟨Z1534,(R Z7131 u71 71),Z1534,Z1534⟩,Z2646,Z3637⟩,⟨⟨(R u16 Z733 16),Z5671,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1817,(R (R Z7532 u44 44) u108 108),Z1817,Z1817⟩,Z2806,Z3875⟩,⟨⟨(R u24 Z1008 24),Z6254,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2164 u108 108),(R Z7841 u128 128),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 (R u91 Z3029 91) 121),Z4392⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4909,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1393 91),(R (R Z6855 u68 68) u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2523 121),Z3386⟩,⟨⟨(R u91 Z554 91),Z5325,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1570 27),(R Z7161 u71 71),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2680,Z3713⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5776,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7701,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2856,Z4128⟩,⟨⟨(R u24 (R u21 Z1097 21) 24),Z6526,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,(R u37 Z2285 37),(R u121 Z3136 121),Z4464⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4980,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1429 91),(R Z7043 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2568,Z3472⟩,⟨⟨(R Z642 u5 5),Z5405,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z7264 u128 128),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,Z2697,Z3780⟩,⟨⟨Z903,(R (R (R Z6002 u44 44) u68 68) u108 108),Z903,Z903⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z7751 u44 44) u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2938 121),Z4220⟩,⟨⟨(R u24 Z1158 24),(R (R Z6636 u44 44) u108 108),(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2329,Z3183,Z4544⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z5069 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1506,(R (R Z7067 u71 71) u128 128),Z1506,Z1506⟩,Z2589,Z3547⟩,⟨⟨(R u16 Z687 16),Z5545,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R Z1734 u38 38),(R Z7369 u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2774 u38 38) u56 56),Z3823⟩,⟨⟨Z934,(R (R (R Z6142 u44 44) u71 71) u108 108),Z934,Z934⟩,⟨(R u121 Z2102 121),(R Z7795 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2955 57),Z4312⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z6704,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R Z2377 u102 102),Z3257,(R Z4608 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1380 91),(R (R Z6778 u68 68) u128 128),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2430,Z3327⟩,⟨⟨Z509,Z5156,Z509,Z509⟩,⟨Z1539,(R Z7135 u71 71),Z1539,Z1539⟩,Z2651,Z3644⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z5735,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1828,(R (R Z7547 u44 44) u108 108),Z1828,Z1828⟩,Z2834,Z4052⟩,⟨⟨(R Z1037 u88 88),Z6364,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2168,Z3052,(R Z4408 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4926,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z1397 27),(R (R (R Z6866 u44 44) u68 68) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2541,Z3413⟩,⟨⟨Z565,(R Z5336 u56 56),Z565,Z565⟩,⟨(R u91 Z1585 91),(R (R Z7171 u71 71) u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2685,Z3743⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5785 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1898 101),(R (R Z7715 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u104 Z2888 104),Z4156⟩,⟨⟨(R u21 Z1104 21),Z6554,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u37 Z2294 37),(R u121 Z3143 121),Z4480⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5014,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1483,(R Z7049 u71 71),Z1483,Z1483⟩,Z2577,Z3493⟩,⟨⟨(R Z666 u69 69),Z5420,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z7275 u44 44) u108 108),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u37 (R u21 Z2710 21) 37),Z3787⟩,⟨⟨Z910,(R Z6018 u68 68),Z910,Z910⟩,⟨(R u101 Z1998 101),Z7756,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2942 121),Z4260⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R Z6644 u44 44) u108 108),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,(R Z2353 u38 38),Z3201,Z4560⟩⟩,⟨⟨⟨Z459,Z5083,Z459,Z459⟩,⟨Z1512,(R (R (R Z7088 u44 44) u71 71) u108 108),Z1512,Z1512⟩,Z2593,Z3564⟩,⟨⟨(R u70 Z705 70),(R Z5555 u56 56),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1760 u102 102),(R (R Z7380 u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R Z2779 u38 38) u56 56),Z3835⟩,⟨⟨(R u27 Z954 27),(R Z6154 u71 71),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2135,(R (R Z7821 u44 44) u108 108),Z2135,Z2135⟩,(R u121 Z2975 121),Z4332⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6731 u68 68) u71 71),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2382,(R Z3262 u128 128),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4720 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1384 91),(R (R Z6805 u68 68) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u16 Z2439 16),Z3352⟩,⟨⟨(R u27 Z518 27),(R Z5204 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1543,(R (R Z7144 u71 71) u128 128),Z1543,Z1543⟩,Z2661,Z3653⟩,⟨⟨(R u16 Z780 16),(R Z5748 u56 56),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u104 Z1845 104),(R (R (R Z7551 u44 44) u108 108) u128 128),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2841,Z4084⟩,⟨⟨(R u21 Z1044 21),(R (R Z6376 u44 44) u108 108),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z2193 u44 44),(R Z3100 u128 128),Z4424⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4955,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1404 27),(R (R Z6873 u68 68) u128 128),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2557,Z3441⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z5352,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u91 Z1592 91),Z7205,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2689,Z3749⟩,⟨⟨(R u65 Z872 65),Z5850,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1958,(R (R Z7734 u44 44) u108 108),Z1958,Z1958⟩,(R u57 Z2916 57),Z4180⟩,⟨⟨(R u70 Z1138 70),(R Z6566 u128 128),(R u70 Z1138 70),(R u70 Z1138 70)⟩,(R u101 Z2310 101),Z3155,Z4512⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),(R Z5025 u56 56),(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R Z1498 u85 85),(R Z7054 u71 71),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2581,Z3517⟩,⟨⟨Z671,(R Z5427 u56 56),Z671,Z671⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7291 u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u101 Z2732 101),Z3811⟩,⟨⟨Z920,(R Z6106 u71 71),Z920,Z920⟩,⟨(R u104 Z2054 104),(R (R Z7777 u44 44) u108 108),(R u104 Z2054 104),(R u104 Z2054 104)⟩,Z2946,Z4276⟩,⟨⟨(R u24 Z1203 24),(R (R (R Z6652 u44 44) u108 108) u128 128),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2358,(R Z3205 u128 128),(R Z4576 u56 56)⟩⟩,⟨⟨⟨Z475,Z5105,Z475,Z475⟩,⟨Z1521,(R (R Z7094 u71 71) u128 128),Z1521,Z1521⟩,Z2618,Z3572⟩,⟨⟨(R u70 Z715 70),Z5591,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1771,Z7385,Z1771,Z1771⟩,Z2792,Z3854⟩,⟨⟨(R u91 Z973 91),(R (R Z6168 u71 71) u128 128),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z2143 u44 44),(R (R Z7825 u44 44) u108 108),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z2979 121),Z4352⟩,⟨⟨Z1330,(R (R Z6738 u68 68) u71 71),Z1330,Z1330⟩,Z2409,Z3270,Z4656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20733 ok20733)
