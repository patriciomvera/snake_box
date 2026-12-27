import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s19894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1112503466699915278) (lf 57349) (lf 57349)) (node (lf 9076653869361316282518) (lf 9445669811227397324848) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 16175128805) (lf 3178845)) (node (node (lf 1243022086067339268) (lf 1153024867290767420) (lf 1243022086067339268) (lf 1243022086067339268)) (lf 141300197728417) (lf 111830139851395718072385586) (lf 13423018008)) (node (node (lf 855771900802187406) (lf 5903651735997144842254) (lf 855771900802187406) (lf 855771900802187406)) (lf 184725470322766) (lf 141304358887615) (lf 8265006119719660945432)) (node (node (lf 1548453) (lf 7674737332057157451802) (lf 1548453) (lf 1548453)) (lf 16980386013) (lf 3277083) (lf 8855446067257749012544))) (node (node (node (lf 303109) (lf 936847139119169562) (lf 303109) (lf 303109)) (node (lf 1531963) (lf 9445669823322025230406) (lf 1531963) (lf 1531963)) (lf 1117024664420122792) (lf 3539303)) (node (node (lf 1677910025) (lf 6493893499862860808200) (lf 1677910025) (lf 1677910025)) (lf 1630279) (lf 8389566549) (lf 13423198254)) (node (node (lf 12953329817) (lf 7305649321597894688782) (lf 12953329817) (lf 12953329817)) (lf 1744981) (lf 70926889525345) (lf 9297915704756752678942)) (node (node (lf 1071961176731410598) (lf 6936768493214165762080) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 794705) (lf 3244331) (lf 1135039060915486832))) (node (node (node (lf 7305658333200028598407) (lf 990890335050367008) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12953559227) (lf 13503521126143398363182) (lf 3391859)) (node (node (lf 50031738707987) (lf 6493974564656153624584) (lf 50031738707987) (lf 50031738707987)) (lf 1712329) (lf 2023639) (lf 136352327729216)) (node (node (lf 10773348921001831055364) (lf 7674737325460087685134) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 5839167513) (lf 9482770504547611443392) (lf 9150422822457658785832)) (node (node (lf 12953460905) (lf 9445669802431304302624) (lf 12953460905) (lf 12953460905)) (lf 123709890896033) (lf 3424567) (lf 9372081028500401651824))) (node (node (node (lf 1216014782356905990) (lf 990890336124108848) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 12819325103) (lf 62129856716849) (lf 12080144436)) (node (node (lf 120958896832666) (lf 8117360100739585015816) (lf 120958896832666) (lf 120958896832666)) (lf 647239) (lf 8389615709) (lf 900806797093486616)) (node (node (lf 26940786647049) (lf 6936714446720102334490) (lf 26940786647049) (lf 26940786647049)) (lf 14832853203) (lf 3326217) (lf 9150593962542034059310)) (node (node (lf 9002857885867424759972) (lf 8117504231320823922724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6778806309) (lf 3293511) (lf 990890333439754248)))) (node (node (node (node (lf 155655) (lf 720660606197432346) (lf 155655) (lf 155655)) (node (lf 4362543145) (lf 7674737350748855124028) (lf 4362543145) (lf 4362543145)) (lf 16175128745) (lf 3293533)) (node (node (lf 1243039680132481028) (lf 1112503470458011718) (lf 1243039680132481028) (lf 1243039680132481028)) (lf 141300197630113) (lf 2007251) (lf 138548666662936)) (node (node (lf 53328528793625) (lf 7305604285601620901902) (lf 53328528793625) (lf 53328528793625)) (lf 132506252353743) (lf 2105473) (lf 1080973871933161496)) (node (node (lf 3288719375) (lf 8117504225823265783834) (lf 3288719375) (lf 3288719375)) (lf 8523620383) (lf 3211553) (lf 9150666030031676768320))) (node (node (node (lf 2617319431) (lf 1153019921233346586) (lf 2617319431) (lf 2617319431)) (node (lf 138001394393243) (lf 8781641085360360095824) (lf 138001394393243) (lf 138001394393243)) (lf 16846282987) (lf 3260781)) (node (node (lf 2214797321) (lf 8117206978352254140424) (lf 2214797321) (lf 2214797321)) (lf 98531217821735768159698950) (lf 16712114357) (lf 13423247412)) (node (node (lf 2617548835) (lf 9445471634152094990350) (lf 2617548835) (lf 2617548835)) (lf 14832804051) (lf 70926620958785) (lf 1080973872335814686)) (node (node (lf 1450033) (lf 8781442900588476366880) (lf 1450033) (lf 1450033)) (lf 6510223393) (lf 3359023) (lf 8412724221582542372950))) (node (node (node (lf 1188963496369373188) (lf 1112492473059868708) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1548469) (lf 131407411994799) (lf 3375481)) (node (node (lf 1270064576834265106) (lf 8117288043145546956808) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 647235) (lf 8389615707) (lf 16107765872)) (node (node (lf 12148088997) (lf 8117504219226196017166) (lf 12148088997) (lf 12148088997)) (lf 8120967253) (lf 3227907) (lf 8265006128515753967656)) (node (node (lf 434227) (lf 7674638258362913259556) (lf 434227) (lf 434227)) (lf 123709823778976) (lf 3277117) (lf 1112477078017802248))) (node (node (node (lf 95668115988614) (lf 1071953476324278320) (lf 95668115988614) (lf 95668115988614)) (lf 17114325151) (lf 13577380161132323012656) (lf 783713201077731358)) (node (node (lf 2214846491) (lf 7674692286165279014920) (lf 2214846491) (lf 2214846491)) (lf 647183) (lf 8389369917) (lf 7822176175558769311768)) (node (node (lf 11879653541) (lf 8781388854094412939290) (lf 11879653541) (lf 11879653541)) (lf 1126020867820241050) (lf 3260687) (lf 963880283500363828)) (node (node (lf 93696104730989123072213014) (lf 9445723847825856102436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15369789605) (lf 3244363) (lf 1071955126732570632)))) (node (node (node (node (lf 548883) (lf 806234503587856410) (lf 548883) (lf 548883)) (node (lf 12953526453) (lf 8117504244514963456060) (lf 12953526453) (lf 12953526453)) (lf 16175112393) (lf 3244383)) (node (node (lf 14429659287) (lf 1071971072536854608) (lf 14429659287) (lf 14429659287)) (lf 9445602263833815416992) (lf 2056403) (lf 13423067166)) (node (node (lf 1297089471455674392) (lf 6493974567954688507918) (lf 1297089471455674392) (lf 1297089471455674392)) (lf 131956429430990) (lf 70927023808625) (lf 8265096191712208519192)) (node (node (lf 7449468943) (lf 9445723842328297963546) (lf 7449468943) (lf 7449468943)) (lf 8523472927) (lf 3178789) (lf 9372062987713613070400))) (node (node (node (lf 10134560903) (lf 891800691847618592) (lf 10134560903) (lf 10134560903)) (lf 1548349) (lf 24428544100) (lf 3211631)) (node (node (lf 828750302635278472) (lf 6051225685288554807304) (lf 828750302635278472) (lf 828750302635278472)) (lf 1035945575462789254) (lf 16443416757) (lf 105565599039546)) (node (node (lf 811043) (lf 8117360104038119899150) (lf 811043) (lf 811043)) (lf 712775) (lf 141304358904001) (lf 9297942731852075089960)) (node (node (lf 62126769446953) (lf 8117414157129253093408) (lf 62126769446953) (lf 62126769446953)) (lf 6510321697) (lf 3178801) (lf 9298194964217533874272))) (node (node (node (lf 92919001325703) (lf 990890335318802468) (lf 92919001325703) (lf 92919001325703)) (lf 4362592287) (lf 8855513644349823500462) (lf 3473785)) (node (node (lf 981886983952621714) (lf 6936714436824497684488) (lf 981886983952621714) (lf 981886983952621714)) (lf 1794255) (lf 17114833147) (lf 131956428636256)) (node (node (lf 11745435815) (lf 9445723835731228196878) (lf 11745435815) (lf 11745435815)) (lf 1549291054145634328) (lf 3326211) (lf 1080973873006903336)) (node (node (lf 1482931) (lf 7305757420083579682852) (lf 1482931) (lf 1482931)) (lf 1153045214430625952) (lf 3375425) (lf 846751500763291656))) (node (node (node (lf 927837191354310790) (lf 936852084572684348) (lf 927837191354310790) (lf 927837191354310790)) (lf 70922862567457) (lf 141303419363537) (lf 109964048228416)) (node (node (lf 88521357615247) (lf 7674737322161552801800) (lf 88521357615247) (lf 88521357615247)) (lf 14027448463) (lf 1153060609606975676) (lf 8264925054926368129048)) (node (node (lf 11879653513) (lf 8117360110635189665818) (lf 11879653513) (lf 11879653513)) (lf 12839492374438441861204) (lf 3195157) (lf 8855446060660679245876)) (node (node (lf 1515671) (lf 8781496952580097933360) (lf 1515671) (lf 1515671)) (lf 1892455) (lf 3178833) (lf 806232303759261710)))) (node (node (node (node (lf 1335431) (lf 846775146571595802) (lf 1335431) (lf 1335431)) (node (lf 12953526441) (lf 9445723861019995635772) (lf 12953526441) (lf 12953526441)) (lf 15369576617) (lf 3391845)) (node (node (lf 14429708439) (lf 1153042462899437660) (lf 14429708439) (lf 14429708439)) (lf 1736904) (lf 1728691) (lf 102265856147496)) (node (node (lf 10805829785) (lf 8117288046444081840142) (lf 10805829785) (lf 10805829785)) (lf 14698586323) (lf 70927023743041) (lf 8486511163792654336024)) (node (node (lf 131403519221903) (lf 7674584212968361459744) (lf 131403519221903) (lf 131403519221903)) (lf 794717) (lf 3309861) (lf 1080987069293920352))) (node (node (node (lf 11208351879) (lf 936836688792412192) (lf 11208351879) (lf 11208351879)) (lf 68723839311925) (lf 1957999) (lf 3375473)) (node (node (lf 828750302635278472) (lf 7674539163777948139528) (lf 828750302635278472) (lf 828750302635278472)) (lf 13490512009) (lf 974935) (lf 13423345728)) (node (node (lf 1351717) (lf 7674692289463813898254) (lf 1351717) (lf 1351717)) (lf 135254360342678) (lf 141303956250817) (lf 9150395800859894513704)) (node (node (lf 1369155863667154990) (lf 8781541979780278698016) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 8657838161) (lf 3391797) (lf 9298276029010826690656))) (node (node (node (lf 109962438312073) (lf 846775148047990832) (lf 109962438312073) (lf 109962438312073)) (lf 12953575611) (lf 8657969263) (lf 3416479)) (node (node (lf 14832607387) (lf 8781388844198808289288) (lf 14832607387) (lf 14832607387)) (lf 5436465223) (lf 16846250171) (lf 139654620758136)) (node (node (lf 15503581351) (lf 7305631313796454940698) (lf 15503581351) (lf 15503581351)) (lf 6241869851) (lf 3211529) (lf 9297969756748374245422)) (node (node (lf 1482805) (lf 9445579732637779984420) (lf 1482805) (lf 1482805)) (lf 15504007331) (lf 3162439) (lf 1112497968739041288))) (node (node (node (lf 679955) (lf 1112510066856788028) (lf 679955) (lf 679955)) (lf 96718788228421268019740704) (lf 17248952497) (lf 95667712540696)) (node (node (lf 105014032031887) (lf 8117504215927661133832) (lf 105014032031887) (lf 105014032031887)) (lf 1071971074416623758) (lf 2089087) (lf 8486313005409049673752)) (node (node (lf 19998916654) (lf 7674692296060883664922) (lf 19998916654) (lf 19998916654)) (lf 1567320846489067604) (lf 3326229) (lf 963880284305670208)) (node (node (lf 1564839) (lf 8781541988576371720240) (lf 1564839) (lf 1564839)) (lf 15504007367) (lf 3293521) (lf 846775145766289422))))) (node (node (node (node (node (lf 155653) (lf 990890333842407438) (lf 155653) (lf 155653)) (node (lf 1515577) (lf 8781641067768174051376) (lf 1515577) (lf 1515577)) (lf 16711999717) (lf 3195229)) (node (node (lf 1243039678253383684) (lf 1153057306910392380) (lf 1243039678253383684) (lf 1243039678253383684)) (lf 106115288670369) (lf 2023669) (lf 117657945423896)) (node (node (lf 855771900802154638) (lf 6051225688587089690638) (lf 855771900802154638) (lf 855771900802154638)) (lf 1513271053890756686) (lf 1153061709118619886) (lf 8855301930079440338968)) (node (node (lf 12617908388) (lf 8117459189826991996954) (lf 12617908388) (lf 12617908388)) (lf 16980353237) (lf 3293467) (lf 9150593972437638709312))) (node (node (node (lf 1105927) (lf 936833392875012122) (lf 1105927) (lf 1105927)) (node (lf 4094124059) (lf 8781641079862801956934) (lf 4094124059) (lf 4094124059)) (lf 1117024664419893416) (lf 3178861)) (node (node (lf 2214797321) (lf 6936615357632695353352) (lf 2214797321) (lf 2214797321)) (lf 12027736550504854511682) (lf 8389566517) (lf 138550143057966)) (node (node (lf 15100813465) (lf 7674584203072756809742) (lf 15100813465) (lf 15100813465)) (lf 7852499029) (lf 70926889525313) (lf 6862999530218191224862)) (node (node (lf 1071953480082833550) (lf 7305703374689027883040) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1056865) (lf 3260715) (lf 8265105231896812109908))) (node (node (node (lf 1122313) (lf 1112510064977739808) (lf 1122313) (lf 1122313)) (lf 12953559221) (lf 13503584177088541343790) (lf 3473779)) (node (node (lf 1270046982769172498) (lf 6936696422425988169736) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 14027399305) (lf 13872528070710259515448) (lf 138551351017536)) (node (node (lf 10773348927598900822020) (lf 8117459183229922230286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 8120967255) (lf 9482761497348356702400) (lf 9297996775047603634216)) (node (node (lf 16174686377) (lf 8781641058972081029152) (lf 16174686377) (lf 16174686377)) (lf 141302345474209) (lf 3473723) (lf 806222407751811080))) (node (node (node (lf 1216014783430647814) (lf 1112510066051481648) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12819325087) (lf 8657969233) (lf 16107044931)) (node (node (lf 1302559) (lf 8781442887394336833544) (lf 1302559) (lf 1302559)) (lf 7449731143) (lf 8658067549) (lf 8264852997332330070040)) (node (node (lf 31338833158153) (lf 7305649328194964455450) (lf 31338833158153) (lf 31338833158153)) (lf 16846135515) (lf 3162383) (lf 9298167915131978907694)) (node (node (lf 1098981675520925874) (lf 8781587017975575740452) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 7852564517) (lf 3342663) (lf 990866692798906376)))) (node (node (node (node (lf 286727) (lf 806232304564568090) (lf 286727) (lf 286727)) (node (lf 4362543129) (lf 8117459208518689669180) (lf 4362543129) (lf 4362543129)) (lf 16711999657) (lf 3342685)) (node (node (lf 10268893331) (lf 990900781685899334) (lf 10268893331) (lf 10268893331)) (lf 7121298999747529801888) (lf 2007219) (lf 95668115193886)) (node (node (lf 53330676293663) (lf 7674539167076483022862) (lf 53330676293663) (lf 53330676293663)) (lf 132506252353737) (lf 70927023841401) (lf 1117002668952191000)) (node (node (lf 7449485359) (lf 8781587012478017601562) (lf 7449485359) (lf 7449485359)) (lf 6107619359) (lf 3244321) (lf 9298239982621621616704))) (node (node (node (lf 4764803079) (lf 806234503990509600) (lf 4764803079) (lf 4764803079)) (node (lf 855787295844221082) (lf 9445723872015111913552) (lf 855787295844221082) (lf 855787295844221082)) (lf 137454927306978) (lf 3309933)) (node (node (lf 3825410057) (lf 8781289765007005958152) (lf 3825410057) (lf 3825410057)) (lf 1035945575865450695) (lf 16980549845) (lf 123157382692916)) (node (node (lf 303139) (lf 6936768483318561112078) (lf 303139) (lf 303139)) (lf 16443482325) (lf 70926084087873) (lf 6641611585233067819048)) (node (node (lf 35737416622121) (lf 9445525687243228184608) (lf 35737416622121) (lf 35737416622121)) (lf 8657838113) (lf 3440943) (lf 8855446079352376918102))) (node (node (node (lf 1188972292462395396) (lf 891811143516471332) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 2072765) (lf 131407143362735) (lf 3408249)) (node (node (lf 10671579283) (lf 8781370829800298774536) (lf 10671579283) (lf 10671579283)) (lf 745551) (lf 8389615675) (lf 16644636792)) (node (node (lf 1026919682362613922) (lf 8781587005880947834894) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 6510256153) (lf 3260675) (lf 9150449844055423057960)) (node (node (lf 483379) (lf 8117360116132747804708) (lf 483379) (lf 483379)) (lf 140752589652128) (lf 3309885) (lf 806234502379896840))) (node (node (node (lf 113260302033030) (lf 891816092325429308) (lf 113260302033030) (lf 113260302033030)) (lf 1581121) (lf 17248952559) (lf 1008893184392585246)) (node (node (lf 2214846479) (lf 8117414143935113560072) (lf 2214846479) (lf 2214846479)) (lf 7449731087) (lf 114852675792889672658288700) (lf 8486258962213521129496)) (node (node (lf 12416524453) (lf 6936768489915630878746) (lf 12416524453) (lf 12416524453)) (lf 1810525) (lf 3293455) (lf 1080973873812209716)) (node (node (lf 1515699) (lf 7305757426680649449520) (lf 1515699) (lf 1515699)) (lf 2007269) (lf 3260747) (lf 1071931486091722760)))) (node (node (node (node (lf 548899) (lf 1112479278249050138) (lf 548899) (lf 548899)) (node (lf 12416622761) (lf 8781587031169715273788) (lf 12416622761) (lf 12416622761)) (lf 16175112361) (lf 3277151)) (node (node (lf 10671546515) (lf 1112519963803762768) (lf 10671546515) (lf 10671546515)) (lf 581699) (lf 2056371) (lf 123155906297886)) (node (node (lf 1297089473536073758) (lf 6936696425724523053070) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 131956429430984) (lf 70927023808609) (lf 9150539907251877609496)) (node (node (lf 91277957943850287122137102) (lf 6493992592248802672672) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 12913288357932333449294) (lf 3195173) (lf 1008923977697722454))) (node (node (node (lf 11208302727) (lf 891811143248035872) (lf 11208302727) (lf 11208302727)) (lf 35738222026805) (lf 24428642416) (lf 3285391)) (node (node (lf 87971199107208) (lf 6493947543058389352456) (lf 87971199107208) (lf 87971199107208)) (lf 1035945575865442438) (lf 991351) (lf 123157785346106)) (node (node (lf 11208532131) (lf 8781442890692871716878) (lf 11208532131) (lf 11208532131)) (lf 5839052823) (lf 141304224751857) (lf 6862999535715749363752)) (node (node (lf 1369129474381430824) (lf 9445579730438756728864) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 70925010313297) (lf 3211569) (lf 9150666047623862812768))) (node (node (node (lf 92369178402950) (lf 1112510065246175268) (lf 92369178402950) (lf 92369178402950)) (lf 4228341807) (lf 9372026984762365821102) (lf 3187075)) (node (node (lf 1319067) (lf 7305649318299359805448) (lf 1319067) (lf 1319067)) (lf 1925327) (lf 16980599019) (lf 138553498501216)) (node (node (lf 15503532199) (lf 6051252716781923729434) (lf 15503532199) (lf 15503532199)) (lf 1549304248956256280) (lf 3547567) (lf 9150593959243499175976)) (node (node (lf 1532083) (lf 7674692301558441803812) (lf 1532083) (lf 1532083)) (lf 6913040483) (lf 3440961) (lf 846775145363636232))) (node (node (node (lf 1204243) (lf 1112503469786923068) (lf 1204243) (lf 1204243)) (lf 70922862469153) (lf 141303419363505) (lf 1080987063388209219)) (node (node (lf 88521357582479) (lf 8117459179931387346952) (lf 88521357582479) (lf 88521357582479)) (lf 16040714439) (lf 1153060609606779068) (lf 900818891721572376)) (node (node (lf 12416524425) (lf 8781442897289941483546) (lf 12416524425) (lf 12416524425)) (lf 1567305453124927572) (lf 3227925) (lf 9150666023434607001652)) (node (node (lf 1564851) (lf 9445579739234849751088) (lf 1564851) (lf 1564851)) (lf 13208400242012121219110) (lf 3211601) (lf 1112477078420455438)))) (node (node (node (node (lf 10872832134) (lf 1112492472388780058) (lf 10872832134) (lf 10872832134)) (node (lf 12953526425) (lf 9445804925813288452156) (lf 12953526425) (lf 12953526425)) (lf 16712081609) (lf 3457381)) (node (node (lf 14429642887) (lf 5682236760618164142088) (lf 14429642887) (lf 14429642887)) (lf 1867976) (lf 9224480056518695862450) (lf 13423149096)) (node (node (lf 12953329823) (lf 8781370833098833657870) (lf 12953329823) (lf 12953329823)) (lf 14295916691) (lf 70927023611969) (lf 8855446045267516456984)) (node (node (lf 131403384938639) (lf 8117306070738196004896) (lf 131403384938639) (lf 131403384938639)) (lf 6510321745) (lf 3326245) (lf 1117015866312949856))) (node (node (node (lf 13355835527) (lf 936847139521822752) (lf 13355835527) (lf 13355835527)) (lf 1423172670715281460) (lf 69826572574823) (lf 3441009)) (node (node (lf 101165808427144) (lf 8117261021547782684680) (lf 101165808427144) (lf 101165808427144)) (lf 14027399367) (lf 2040055) (lf 116561118134336)) (node (node (lf 55528894308389) (lf 8117414147233648443406) (lf 55528894308389) (lf 55528894308389)) (lf 135254360244374) (lf 141303956119745) (lf 9297969753449839362088)) (node (node (lf 1369155863667154984) (lf 9445624766435030515744) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 6510223393) (lf 3424565) (lf 9372063005305799114848))) (node (node (node (lf 1171471) (lf 891811144321777712) (lf 1171471) (lf 1171471)) (lf 12953575599) (lf 7584211025) (lf 3359103)) (node (node (lf 1548449) (lf 6936768480020026228744) (lf 1548449) (lf 1548449)) (lf 663631) (lf 16846119099) (lf 139654889193596)) (node (node (lf 1384489) (lf 7674566195271317061658) (lf 1384489) (lf 1384489)) (lf 745555) (lf 3227913) (lf 9297996778346138517550)) (node (node (lf 4094074917) (lf 7674737337554715590692) (lf 4094074917) (lf 4094074917)) (lf 15772442787) (lf 3211591) (lf 936847137911209992))) (node (node (node (lf 945853788618670227) (lf 1071960077420576828) (lf 945853788618670227) (lf 945853788618670227)) (lf 106115691323553) (lf 16174948529) (lf 98966247473176)) (node (node (lf 7010483411371519295630) (lf 8781587002582412951560) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1712209) (lf 8658083951) (lf 8855247886883911794712)) (node (node (lf 19998916642) (lf 8117414153830718210074) (lf 19998916642) (lf 19998916642)) (lf 123709890978005) (lf 3162395) (lf 1008916280579457088)) (node (node (lf 1564823) (lf 9445624775231123537968) (lf 1564823) (lf 1564823)) (lf 16040911047) (lf 3342673) (lf 891811142040076302))))) (node (node (node (node (node (lf 286725) (lf 1071955127135223822) (lf 286725) (lf 286725)) (node (lf 4362543157) (lf 9445723854422925869104) (lf 4362543157) (lf 4362543157)) (lf 15504023753) (lf 3244381)) (node (node (lf 1243039680132481042) (lf 936857586157355078) (lf 1243039680132481042) (lf 1243039680132481042)) (lf 141300197695665) (lf 2056437) (lf 123155503644696)) (node (node (lf 1318945) (lf 6493947546356924235790) (lf 1318945) (lf 1318945)) (lf 1513271053890756686) (lf 1153061709118619838) (lf 963880281621315608)) (node (node (lf 1433647) (lf 8781541976481743814682) (lf 1433647) (lf 1433647)) (lf 1135030266232520916) (lf 3326235) (lf 9298167925027583557696))) (node (node (node (lf 1006706695) (lf 990890334647713818) (lf 1006706695) (lf 1006706695)) (node (lf 8254890043) (lf 9445723866517553774662) (lf 8254890043) (lf 8254890043)) (lf 1117024664285675688) (lf 3195245)) (node (node (lf 270361) (lf 7305550239107557474312) (lf 270361) (lf 270361)) (lf 12027664488512300269574) (lf 16980582645) (lf 102266661453876)) (node (node (lf 15101075617) (lf 8117306060842591354894) (lf 15101075617) (lf 15101075617)) (lf 761941) (lf 70926621089889) (lf 7896017198347805163550)) (node (node (lf 1071961176731410574) (lf 7674638256163890004000) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 794657) (lf 3309867) (lf 9150548947436481200212))) (node (node (node (lf 22541666164743) (lf 806241101328810020) (lf 22541666164743) (lf 22541666164743)) (lf 1581245) (lf 132507192090799) (lf 3539315)) (node (node (lf 1270064574955216914) (lf 7305631303900850290696) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1646729) (lf 17249018041) (lf 139650862661696)) (node (node (lf 10773348927599102173188) (lf 8781541969884674048014) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 6510272537) (lf 3162371) (lf 900825489865179176)) (node (node (lf 16174817457) (lf 9445723845626832846880) (lf 16174817457) (lf 16174817457)) (lf 141302345375905) (lf 3522875) (lf 806229004821676040))) (node (node (node (lf 1216014783430770703) (lf 1071953475719815216) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 12819226783) (lf 8657969201) (lf 109961363873816)) (node (node (lf 18144022454287) (lf 9445525674049088651272) (lf 18144022454287) (lf 18144022454287)) (lf 5302181903) (lf 8658067517) (lf 6641584554839210524696)) (node (node (lf 11879653543) (lf 7674584209669826576410) (lf 11879653543) (lf 11879653543)) (lf 14698569883) (lf 3211535) (lf 8855274923874838855732)) (node (node (lf 1098981675319574692) (lf 9445669804630327558180) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1603345245797105700) (lf 3162443) (lf 1112510063367127048)))) (node (node (node (node (lf 548871) (lf 720660610760835098) (lf 548871) (lf 548871)) (node (lf 8120705081) (lf 8781541995173441486908) (lf 8120705081) (lf 8120705081)) (lf 15503794345) (lf 3162463)) (node (node (lf 10671562903) (lf 1153030368271532102) (lf 10671562903) (lf 10671562903)) (lf 9445602264933595480224) (lf 2023635) (lf 102265185058846)) (node (node (lf 53330676293657) (lf 8781343811501069385742) (lf 53330676293657) (lf 53330676293657)) (lf 123159329751240) (lf 70927023841393) (lf 1144024266716463128)) (node (node (lf 61026184060943) (lf 9445669799132769419290) (lf 61026184060943) (lf 61026184060943)) (lf 8523571231) (lf 3277089) (lf 9372026958916594040896))) (node (node (node (lf 4764852231) (lf 806241101060374560) (lf 4764852231) (lf 4764852231)) (lf 1126004373065261234) (lf 8389533797) (lf 3342701)) (node (node (lf 88520954929289) (lf 9445372551661757775880) (lf 88520954929289) (lf 88520954929289)) (lf 963883583378350214) (lf 16443547861) (lf 131953475846196)) (node (node (lf 6644080675) (lf 7305703364793423233038) (lf 6644080675) (lf 6644080675)) (lf 134155184283858) (lf 116061638510497148122693696) (lf 6862972514117985091624)) (node (node (lf 62125695688745) (lf 7305757417884556427296) (lf 62125695688745) (lf 62125695688745)) (lf 6510321745) (lf 3457327) (lf 9150593984532266614870))) (node (node (node (lf 9740061028098481635332) (lf 1112497970618089508) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 4362592315) (lf 9372026984762366017742) (lf 3424633)) (node (node (lf 12550660251) (lf 9445453616455050592264) (lf 12550660251) (lf 12550660251)) (lf 745539) (lf 8523833403) (lf 17047289982)) (node (node (lf 3154452519) (lf 9445669792535699652622) (lf 3154452519) (lf 3154452519)) (lf 8120868889) (lf 3293443) (lf 9298023796645367906344)) (node (node (lf 417827) (lf 8781442902787499622436) (lf 417827) (lf 417827)) (lf 1153045214430625952) (lf 3326269) (lf 792708304630841352))) (node (node (node (lf 113261375774854) (lf 936852081955274803) (lf 113261375774854) (lf 113261375774854)) (lf 35738221944865) (lf 16175194321) (lf 864783491928686632)) (node (node (lf 17044242358287) (lf 8781496930589865377800) (lf 17044242358287) (lf 17044242358287)) (lf 14027448519) (lf 141304224768221) (lf 8855193843688383250456)) (node (node (lf 11342749833) (lf 7305703371390492999706) (lf 11342749833) (lf 11342749833)) (lf 53332555817045) (lf 3326223) (lf 8855401024664405458996)) (node (node (lf 1564857) (lf 7674692308155511570480) (lf 1564857) (lf 1564857)) (lf 1876133) (lf 3293515) (lf 1153019920025387016)))) (node (node (node (node (lf 9518817198302440767492) (lf 806241100657721370) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12416622745) (lf 9445669817824467091516) (lf 12416622745) (lf 12416622745)) (lf 16711983305) (lf 3318163)) (node (node (lf 14429642899) (lf 1153035865829670992) (lf 14429642899) (lf 14429642899)) (lf 680003) (lf 1859795) (lf 131951999451166)) (node (node (lf 10625756967207516225560) (lf 7305631307199385174030) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 6107619411) (lf 70927023808577) (lf 8265105198911463276568)) (node (node (lf 97318524477583) (lf 6936714450018637217824) (lf 97318524477583) (lf 97318524477583)) (lf 12913153246644708950046) (lf 3227941) (lf 1080981571735781462))) (node (node (node (lf 13355786375) (lf 891800695136108576) (lf 13355786375) (lf 13355786375)) (lf 68723839311931) (lf 24428642404) (lf 3309935)) (node (node (lf 101165808427158) (lf 6936669400828223897608) (lf 101165808427158) (lf 101165808427158)) (lf 14027399367) (lf 1040503) (lf 131953878499386)) (node (node (lf 15235063971) (lf 9445525677347623534606) (lf 15235063971) (lf 15235063971)) (lf 5839052823) (lf 141304224686305) (lf 7084360464600666636328)) (node (node (lf 11216124835161333678120) (lf 7674737335355692335136) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 53332555735073) (lf 3244337) (lf 9298240000213807661152))) (node (node (node (lf 109961364447366) (lf 1071955128611618852) (lf 109961364447366) (lf 109961364447366)) (lf 8523341883) (lf 9372026984762097385646) (lf 3219847)) (node (node (lf 1548443) (lf 7674584199774221926408) (lf 1548443) (lf 1548443)) (lf 15705260238) (lf 16980599003) (lf 138554572243056)) (node (node (lf 11745419427) (lf 6493974574551758274586) (lf 11745419427) (lf 11745419427)) (lf 1794139) (lf 3383707) (lf 9298167911833444024360)) (node (node (lf 1466531) (lf 8117414159328276348964) (lf 1466531) (lf 1466531)) (lf 15504023779) (lf 3522881) (lf 846751504722788360))) (node (node (node (lf 188435) (lf 990895284127760444) (lf 188435) (lf 188435)) (lf 96718788228421268288241712) (lf 132507191877809) (lf 86871619387416)) (node (node (lf 105014166282383) (lf 8781541966586139164680) (lf 105014166282383) (lf 105014166282383)) (lf 13893165199) (lf 1139548161054572732) (lf 7896017195049270280216)) (node (node (lf 6789194545579406164104) (lf 9445525683944693301274) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1567320846489067610) (lf 3277077) (lf 9298239976024551850036)) (node (node (lf 1466535) (lf 7674737344151785357360) (lf 1466535) (lf 1466535)) (lf 13208400238163494748198) (lf 3244369) (lf 806234502782550030)))) (node (node (node (node (lf 73733) (lf 891811142845382682) (lf 73733) (lf 73733)) (node (lf 12416524441) (lf 8117504250012521594950) (lf 12416524441) (lf 12416524441)) (lf 16174882985) (lf 3408231)) (node (node (lf 1253401) (lf 5903597689503081414664) (lf 1253401) (lf 1253401)) (lf 15302557896) (lf 8121131061) (lf 98967723868206)) (node (node (lf 15100813471) (lf 6493992582353198022670) (lf 15100813471) (lf 15100813471)) (lf 14430134419) (lf 70926889590897) (lf 9150593950447406153752)) (node (node (lf 131404458745999) (lf 8781388857392947822624) (lf 131404458745999) (lf 131404458745999)) (lf 8657838173) (lf 3162411) (lf 1135030264822464608))) (node (node (node (lf 13355901063) (lf 936836691409895456) (lf 13355901063) (lf 13355901063)) (lf 1423205656265465914) (lf 62129856897071) (lf 3482023)) (node (node (lf 1269787) (lf 8781343808202534502408) (lf 1269787) (lf 1269787)) (lf 114912455614601) (lf 2089207) (lf 123158187999296)) (node (node (lf 10773132748219717271556) (lf 8781496933888400261134) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 6510272597) (lf 141303419248833) (lf 7084387486198430908456)) (node (node (lf 12953460911) (lf 8117504229121800667168) (lf 12953460911) (lf 12953460911)) (lf 8657838113) (lf 3359031) (lf 9298276037806919712880))) (node (node (node (lf 25840603750407) (lf 1112497971423395888) (lf 25840603750407) (lf 25840603750407)) (lf 12953575583) (lf 7584210993) (lf 3383707)) (node (node (lf 1810593) (lf 7305703361494888349704) (lf 1810593) (lf 1810593)) (lf 7449747535) (lf 9372081034554964132026) (lf 6420178589958019465240)) (node (node (lf 22542605918217) (lf 8781370839695903424538) (lf 22542605918217) (lf 22542605918217)) (lf 745499) (lf 3260681) (lf 9298023799943902789678)) (node (node (lf 93091568025198314593337380) (lf 8117459195324550135844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1053968771944571042) (lf 3227975) (lf 1112503466297262088))) (node (node (node (lf 3556974611) (lf 1153024867290284083) (lf 3556974611) (lf 3556974611)) (lf 141300197744817) (lf 141303419117745) (lf 102264782405656)) (node (node (lf 720663361889681550) (lf 8781641045777941495816) (lf 720663361889681550) (lf 720663361889681550)) (lf 1513271053890756686) (lf 115457138711704186634747966) (lf 9297969744653746339864)) (node (node (lf 1450149) (lf 8781496940485470027802) (lf 1450149) (lf 1450149)) (lf 14832853205) (lf 3195163) (lf 1080973874617516096)) (node (node (lf 1368215) (lf 8117504237917893689392) (lf 1368215) (lf 1368215)) (lf 15503777959) (lf 3227993) (lf 1112497969141694478))))) (node (node (node (node (node (lf 548869) (lf 1153019920428040206) (lf 548869) (lf 548869)) (node (lf 8120639541) (lf 9445804919216218685488) (lf 8120639541) (lf 8120639541)) (lf 15504023721) (lf 3277149)) (node (node (lf 1243039680132431876) (lf 936857582130823238) (lf 1243039680132431876) (lf 1243039680132431876)) (lf 141300197695649) (lf 2007267) (lf 131951596797976)) (node (node (lf 35736342749209) (lf 6936669404126758780942) (lf 35736342749209) (lf 35736342749209)) (lf 184725470445649) (lf 1153061708850118846) (lf 1008916277895102488)) (node (node (lf 4228259887) (lf 9445624763136495632410) (lf 4228259887) (lf 4228259887)) (lf 6510305367) (lf 3178785) (lf 9371954901322555981888))) (node (node (node (lf 1543577607) (lf 1071955127940530202) (lf 1543577607) (lf 1543577607)) (node (lf 94905178124558541550665754) (lf 9445804931310846591046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040943843) (lf 3244397)) (node (node (lf 204809) (lf 7674485120582419595272) (lf 204809) (lf 204809)) (lf 12027736546106338197510) (lf 16712114389) (lf 105565196386356)) (node (node (lf 1008911880453079192) (lf 8781388847497343172622) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 958549) (lf 70926621089857) (lf 1026930676807270430)) (node (node (lf 8781505959783715618958) (lf 8117360113933724549152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8657838161) (lf 3326251) (lf 9150593983432754987092))) (node (node (node (lf 9740061028098481635332) (lf 846775147242684452) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 16980123837) (lf 132507192058031) (lf 3252619)) (node (node (lf 1270064576834289691) (lf 7674566185375712411656) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 14027399305) (lf 1153058410315284664) (lf 15034024032)) (node (node (lf 15369281699) (lf 9445624756539425865742) (lf 15369281699) (lf 15369281699)) (lf 8120885273) (lf 3195139) (lf 7822284270745919422504)) (node (node (lf 1080969475564880040) (lf 7305703376888051138596) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 140752589652176) (lf 3178813) (lf 806232303356608520))) (node (node (node (lf 9961593105864873598982) (lf 1071955129416925232) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 17114325167) (lf 7583965233) (lf 1008889885857701912)) (node (node (lf 34636831121435) (lf 7305757404690416893960) (lf 34636831121435) (lf 34636831121435)) (lf 909391) (lf 8389566557) (lf 6862945483724127797272)) (node (node (lf 11342766217) (lf 8117306067439661121562) (lf 11342766217) (lf 11342766217)) (lf 16846119067) (lf 3244303) (lf 9297996781644673400884)) (node (node (lf 466983) (lf 8781641061171104284708) (lf 466983) (lf 466983)) (lf 1876195) (lf 3195211) (lf 1071931485487259656)))) (node (node (node (node (lf 286739) (lf 1112477079225761818) (lf 286739) (lf 286739)) (node (lf 8120639513) (lf 9445624781828193304636) (lf 8120639513) (lf 8120639513)) (lf 16712081637) (lf 3211615)) (node (node (lf 10268893319) (lf 990906279244038224) (lf 10268893319) (lf 10268893319)) (lf 9445602264933327044768) (lf 2056419) (lf 105563719991326)) (node (node (lf 1297071879269629976) (lf 6051252710184853962766) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 131955422773448) (lf 70927023841345) (lf 7896161310237346398232)) (node (node (lf 7449600047) (lf 8781641055673546145818) (lf 7449600047) (lf 7449600047)) (lf 8523538463) (lf 3326241) (lf 9298276011418640646208))) (node (node (node (lf 9597689991) (lf 846775146974248992) (lf 9597689991) (lf 9597689991)) (lf 1126003273486450842) (lf 200119438671972) (lf 3162479)) (node (node (lf 101715631349897) (lf 5903651732698609958920) (lf 101715631349897) (lf 101715631349897)) (lf 1035941177416278150) (lf 16443547829) (lf 138550545711156)) (node (node (lf 319523) (lf 7674638246268285353998) (lf 319523) (lf 319523)) (lf 5839151175) (lf 141304358904033) (lf 7084333443002902364200)) (node (node (lf 62126769446959) (lf 7674692299359418548256) (lf 62126769446959) (lf 62126769446959)) (lf 8657838173) (lf 3522863) (lf 9298167937122211463254))) (node (node (node (lf 1188972293469052932) (lf 936847139790258212) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 4362592303) (lf 9372026984762366017710) (lf 3449251)) (node (node (lf 14698143899) (lf 6493992579054663139336) (lf 14698143899) (lf 14698143899)) (lf 181425459019842) (lf 8255135803) (lf 131955757547606)) (node (node (lf 6912598055) (lf 8781641049076476379150) (lf 6912598055) (lf 6912598055)) (lf 8120967193) (lf 3318163) (lf 9371810772940340330536)) (node (node (lf 417811) (lf 9445525689442251440164) (lf 417811) (lf 417811)) (lf 140752589553824) (lf 3350935) (lf 806241099449761800))) (node (node (node (lf 113261375897743) (lf 936852088599216188) (lf 113261375897743) (lf 113261375897743)) (lf 70922862567473) (lf 16175194289) (lf 109962840268846)) (node (node (lf 2080595983) (lf 9445579717244617195528) (lf 2080595983) (lf 2080595983)) (lf 16040730831) (lf 1153060609606975708) (lf 9150341748868272947224)) (node (node (lf 12416589993) (lf 7674638252865355120666) (lf 12416589993) (lf 12416589993)) (lf 68725987057749) (lf 3178773) (lf 9298122882434240004148)) (node (node (lf 1515687) (lf 8117414165925346115632) (lf 1515687) (lf 1515687)) (lf 16443547813) (lf 3342667) (lf 806229005224329230)))) (node (node (node (node (lf 1204359) (lf 1112485875318915098) (lf 1204359) (lf 1204359)) (node (lf 16711622837) (lf 8781641074365243818044) (lf 16711622837) (lf 16711622837)) (lf 16711983273) (lf 3342687)) (node (node (lf 10671546503) (lf 1071977669606621276) (lf 10671546503) (lf 10671546503)) (lf 811075) (lf 1859763) (lf 95668786282536)) (node (node (lf 1297089473536073752) (lf 7674566188674247294990) (lf 1297089473536073752) (lf 1297089473536073752)) (lf 14430150867) (lf 70927023743073) (lf 9150548914451132366872)) (node (node (lf 131404458762415) (lf 7305649331493499338784) (lf 131404458762415) (lf 131404458762415)) (lf 1843297) (lf 3260709) (lf 1117010368754810966))) (node (node (node (lf 10134610055) (lf 1112497970349654048) (lf 10134610055) (lf 10134610055)) (lf 68723570860085) (lf 200119438671972) (lf 3342703)) (node (node (lf 101165338640520) (lf 7305604282303086018568) (lf 101165338640520) (lf 101165338640520)) (lf 1646791) (lf 974951) (lf 138550948364346)) (node (node (lf 1017911383462019235) (lf 7305757407988951777294) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 135254360342726) (lf 141304224686273) (lf 8264952085320225423400)) (node (node (lf 1369155862660497448) (lf 8117459193125526880288) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 70925010313249) (lf 3309873) (lf 9372026976508780085344))) (node (node (node (lf 109962438189190) (lf 1153019921904435236) (lf 109962438189190) (lf 109962438189190)) (lf 8523341871) (lf 1974385) (lf 3391869)) (node (node (lf 1810587) (lf 8117306057544056471560) (lf 1810587) (lf 1810587)) (lf 1695823) (lf 17114816731) (lf 138555109113976)) (node (node (lf 15503515811) (lf 6936696432321592819738) (lf 15503515811) (lf 15503515811)) (lf 761947) (lf 3178761) (lf 9372080988917983051816)) (node (node (lf 1466515) (lf 8781496945983028166692) (lf 1466515) (lf 1466515)) (lf 15369789603) (lf 3547567) (lf 891811141637423112))) (node (node (node (lf 221203) (lf 990895280101228604) (lf 221203) (lf 221203)) (lf 96718788228421268288241696) (lf 17248952529) (lf 92369177608216)) (node (node (lf 87421577519247) (lf 9445624753240890982408) (lf 87421577519247) (lf 87421577519247)) (lf 16040714383) (lf 1153060609204125884) (lf 8264952076524132401176)) (node (node (lf 19998818338) (lf 7305757414586021543962) (lf 19998818338) (lf 19998818338)) (lf 1567320846287716436) (lf 3293461) (lf 9298167921729048674362)) (node (node (lf 1466519) (lf 8117459201921619902512) (lf 1466519) (lf 1466519)) (lf 16040911075) (lf 3260753) (lf 806241099852414990)))) (node (node (node (node (lf 2483101701) (lf 936833390257528858) (lf 2483101701) (lf 2483101701)) (node (lf 16711622809) (lf 8781587036667273412678) (lf 16711622809) (lf 16711622809)) (lf 16711753897) (lf 3457383)) (node (node (lf 1677910025) (lf 6051171642093026263048) (lf 1677910025) (lf 1677910025)) (lf 1867988) (lf 8389566565) (lf 105564793733166)) (node (node (lf 123705863954585) (lf 6936714440123032567822) (lf 123705863954585) (lf 123705863954585)) (lf 14698569875) (lf 70926889590849) (lf 9298167903037351002136)) (node (node (lf 855780697969049742) (lf 9445471644047699640352) (lf 855780697969049742) (lf 855780697969049742)) (lf 6510321697) (lf 3195179) (lf 1144037464077221984))) (node (node (node (lf 13356032135) (lf 1112503467907874848) (lf 13356032135) (lf 13356032135)) (lf 1423205656265465908) (lf 13503584177088541540430) (lf 3539313)) (node (node (lf 50031738740763) (lf 6051252706886319079432) (lf 50031738740763) (lf 50031738740763)) (lf 13490512009) (lf 2023655) (lf 131954281152576)) (node (node (lf 10773348927599102173218) (lf 9445579720543152078862) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 8120885333) (lf 9482770506746634698944) (lf 8264979106917989695528)) (node (node (lf 16174686383) (lf 8781587015776552484896) (lf 16174686383) (lf 16174686383)) (lf 141302345474257) (lf 3408183) (lf 9372063014101892137072))) (node (node (node (lf 1215997190170861574) (lf 936847140595564592) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 17114341567) (lf 70926084202577) (lf 3211649)) (node (node (lf 1810621) (lf 7674638242969750470664) (lf 1810621) (lf 1810621)) (lf 5436465167) (lf 2072701) (lf 7084261376612771282968)) (node (node (lf 26940786663433) (lf 9445453626350655242266) (lf 26940786663433) (lf 26940786663433)) (lf 8255135771) (lf 3293449) (lf 8855446057362144362542)) (node (node (lf 846777897163571364) (lf 8781541981979301953572) (lf 846777897163571364) (lf 846777897163571364)) (lf 1876069) (lf 3260743) (lf 990866690986631176))) (node (node (node (lf 5704687641) (lf 1153024870713393212) (lf 5704687641) (lf 5704687641)) (lf 141300197744801) (lf 1153054011731607728) (lf 105563317338136)) (node (node (lf 855771900802187414) (lf 9445723832432693313544) (lf 855771900802187414) (lf 855771900802187414)) (lf 184724396580942) (lf 141304358985967) (lf 7896071238244798824472)) (node (node (lf 1548465) (lf 9445579727140221845530) (lf 1548465) (lf 1548465)) (lf 15101305045) (lf 3244315) (lf 1117002671636545600)) (node (node (lf 2023591) (lf 8781587024572645507120) (lf 2023591) (lf 2023591)) (lf 9076870067985174806694) (lf 3277145) (lf 936847138313863182))))))
set_option maxRecDepth 524288 in
private def p19894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17bc1e08aa714152ac6319855c954f138c50783c5154d0f062f78a97016e0f0416b831105ce11b450645ef952e02dc13585ef1416138c50782e7141a11c416b865e955f0e5c35fc32506e51ae60468a5e8bdf02dc54b89ad035217bc1df8a0f051a09cc35f830b0d7117be05b89ad152e06a42f78a0f051a09cc1d586bc8bdf0b9c2f78a0c955b03a41d28a3c9557029400e8082952f02dc16d8a08944b0dcc39dca830be51c0e1ef8321053d189631286550be5197e160830e816f1cec13587030cbe139416b84e9144a0f1454b826d05ce288c238830f058606a447980a90d0e1afc10d828b03f602da554c0830ab215c632a8570954f0b5c23b8310954b07ec14547038e7609ac0d4865f07820efc14683bf078213944dd80a504da0dfc14c830b058602cc3814aa381d22a7232fc26b0cbe1cea2f7c2d70bdd197e27282d7062211b416b831108ee197a1c2c38506562a861948a7c8ae7191c2b94a9f80ee032254cc0a7009f0074027422d83a608b239dc26b05b629cc06e8a9901ae038c4da826d05d2250416b89810e762a344788a9d81462a3c0878a9b8af6194c2c3473b81c61cea54cc0d705ae0ba44a089b504da2604074806f0e76260254bc4e9136d2a4e0178056950b17ec2c7c5cf0b1d29f616a8a798852109c24d473b830a06e4542873a94e713a450e411384da044a537c27f040213142a145a58c2a169453e4a6d85b60b9c50f45c9831606e2135c26b0b920ba449b4a278c4610ca303c077010117262e4826b05d20b2c21986290c66181c06e8a6d1285261e161830c888b111416a4743894a13d22e4c74304da09ac4c384330c5218cc2e48607047a062416582231212035c4a183b106e9261e1368a728e8709ac16d89b5122a10cc17586250c5226e432a86330b66181c54c89bb04de06240dc473b8af62a3a32fc2e7144d16763a182330e7514b610d828a8723088c53d823d0b3a194c2e3426b84d60e4416580dd141610cc31486330c0e29b2135c43307220b6c13580e301e214b432f850904de0374242811b0d85197e31186530af60b5c1738a8f1536261c1e283108a5b0b2c537898084d70b6c1c882d714ea0374035806f0046061429684330596189431486550c6616cc30381b904de09ac1cb83c506ea2892135c6250caa16cc0dc826b024e027416586250c52195431985590c0e197c4798a6d864a0dda32fc01d009114b616b80dd14ea0b2c53c88f1143a10cc13586230c4e18a432986470c6615ec2b9860706ea0e5c09380d3013a260403b801d019208cc040439185b629b44d68a090866189431486550c66162432f860705ce28345498a0f04e60eac296839102252a4e16b82cb08e20c441cb83bf06ea282a536ca6d1526038c54b4a9b930a11c44c34a9784da10cc31286550b120e940894a93952629b2539c1b90b6619545394a6d85b606a44da84330c46189431482e70ca6195431989b90af616742d98607152e038c536895915320a344dd826f0d86035c2424a9985ae0b2c2388311072e0efc1ba89b6952f0b5c165806f030a29f40dc895901ae09bc4db89bb06ea11c41cb8310952b06140bb4a9384da29e616b843314f21892548c6330b9129b61658a6c951f0b2c2dd4a8d805e01b2545c46b09fe114a544c6330b1929be5378432950f1674542c6530b6129be5378622950719543014a8187760c1a53fc62914a60dd253ec18514f7088c0bc4a798caa16cc0dc818500dd29de1f6829a94eb00bc0354a738c4a10ca228c46f08a129c6319858094df194c2bd8a6d8446031a535c433050f2964304427f84fe0a1c1004a6983ae075400d4a6787f60adc1574a658c2a16da531c5fb0c160bfc165837294c30e841d183991455297e02b8055043a02d252ec0f301ea080252dc3b5060d296630a862a94af087405c4a3f812a0ce2282c4bd0a0908ae0e9822a8bdf11c418845638092158c329855684c717bc167422b84c608aa263c4bb098d156e323855a8f7b159432dc6550c49193e04680b4844f072c113464d83e207b407d461f83da02d22eac65d0cb516f61ae80ef018916ee03b80c48b73193c2dd426784ce11422bac5d303f3193c32641e583a207920f1c1d10422078a080c1f90c9503f607e81fb0201155632a85888aa7154c2ea44f78c7a187a0fcc6590b7107862aa85bd03d106960e881e08347068c0fc81a489e718cc2ba41df83a2077a242c4f7090a13ca3dbc4c101220c5c19c471783a608aa148c4ab09e909e6127827903d228fc2e840bb890a124419640b3817607c4059428d852207b414647138f0e1edc29387ba8e231e243de850f0f7d1706142827d040116ae0c981e90b56193c2e045ad8c7a16b219fc33f0e261c5c19e871c867f1c3c38a833f0e211c3e1a183490e1d054e035806d00ae015404c8265043a054a52ac6530b39294e31986068a9f153c2d245998c2a16622cfc6550b3d29460c68062949f018c518ca310b3d2936177846d061d292e0c5817694930064523c17100ad291632c86408bb3194c2ec4a438b2619542ac4a4188ba10c251fc65d0b7928f60518110947700b40314a3985de0c3a51bc6530ac502b60568200946b194c2bd4a338afa28c632a85648b2b191c2ca44a185e201b21b7c36f094213aa0a9c4bf02a60802517c21b024202d20b2c16f02ca0802516c3d307e5) (ReplayFast.packedGroup 6 0xdca573c5450aae012a02ec0ed00ba008c01685cf14112b9601081450e06021a522c0350035017602e89ed15c2034c4bc8359031229142b280ef00cd19ae27184650865017633588e901a625e403b8ae106b203b40be89d3004204ac572855104c616142d380c500ba05da572c29315be2822571c29900aa1edc156466b81a625e45708359004a19ac56889ec8cd7007401280d312f201dc570835902fa274c2a880ef15aa180455783990cd52b460c48a450aca018a522c59f03122a8c2f3455182561544131486d8aae176415242898312293c52240ed942621b422e89ed01da24e406e8a1101a625e41ac8077051121c62a5862290db03b449c865314120a4c06e8a111426034c4bc835900ee098c2c280c51272194c50482930a96188c21883df0c02179c318829f06420dcc14489ed03160e2422142898ca62824149817d13a6008409582630b4e15440bb8023030a01a2076ca13051203b2270cae502ed0a5e2a582958c020dca144c45d13da116450a828901a625e403b8ae106b205f44e98021032204ac0bb85a10b46153c2b98a530bca2abc14981271412027415b808306420a62076ca1315c603b40c142558af218b2076c87110da284c5708ae313da034c4bc80ed11d209541498a09057229da12ac07706b2098c2c285bc81db01dc1ac818d07ba15942b5865b0afa179c53285bf08662b440628297052a06e40db844309c2139c12a80ed0412057c0b54ae58b4e098a571c0d312f201dc0be89d3032204ac0bb85a314e216f2570c0dd14210f760128a50826b04d41ee46338c66187256fc0350b9d0ebe1d78ad295bb06440bb4adb952a01b202fc18900bd04ce099801a95b30a2423981c68c2b00d430a4ad5946a0d6456a80c495af28d41ac80c915ab00442a54ad3864a0de2568c359153d2b3e01280488cbb0b8432e8938959b06640364acb82ca071a55cc3310ca92a8e0098176951700940304a73833201ba1f4c2f305590f761f483f707b929be0cc82f700dd29b60c8806294cf0cc41524a45831205e251fc18d0e8528ee07785bd145b00240304879831a110a387c3fb055d197650486598076173a32bc2bf00b1195601682a48ca70bd401d806a8c8f0624031800b02ed19160c487428c870624031464185ae01bc03581990076284c1718a0882a700bc0a9463d85b20c02222c2f70889175e2148a8a89fb0d3c38744c3896e28b21fac4b707e90fce25b83f2896712cc26142a9896a13f2153c29305510a8e14982a283bb0a4c15341c983920772152c2930549173e1798a668b8b175c2e245af8bae16ba2a8c5cf0aa117362e785cc8b4f173c2d3459b8b9e166a2c2c5cf0b0915e62e785788adb173c2b645e78caa179a2a3c6550a8d164e32a85928c3718f430d46338cb21902317c6590cad186632c86188b5319742d445ff8c6617fa2a4c6470a9117f632385fc8bbb191c2ee454b8ca6152a2a2c6530a891836329862e8bdb194c30644818c8a12022f5c64309010b3e2f582ce8bd317a416745e78bce0b3a2f2c5ed059d152e2f282ce802b152c00a45478a8e00522a8c551002915362a680148a93152400a45458a8a00523a1c2e514751a6618e8a3e8a0712f4281422f83a608ba283c4bd0a0d01ee0eb807a87ff12fc1ff413783aa04da19bc4c1066d0ce626083388677130419d419b85ee066a31ac2f114e9184e31986128c5700d415c8a468c2b0ae402b43ef86560d8e1f7829e86c30d8c1b0460387be172e162829a8b7f185431a45a587ce0fac24d456184f6065c0e34391803a0e421e1c0a70bf601241e0c5cf0ac10e46053804883d305c402c41b3877e0c420d8c4e906e906760158ab6818f031c3a182e1141105ae0f48481148a16fa063c0b7018e0b8443c40c7816e119c0d983c305c205ac07180f11302088c1e081af018d05ae05b846714da06cc1e182e11112221416b819b08ae06a4037806b030a067401b820101a62ae44c08391044606c434c816b03050f0e0d980b708ce29b422b82d709be29cc1e1819b05c2221444485a501ea03cc537419b8072066c03645a580de01ac0cd819d006e29ba0d9c0b70b4a0b840d945b786320da20d9c46714e60b5c16589b5143a0e7c13683750c12180c30a86550c5616dc2e58589086a08fc0d980e30225076607b8200836707641ef806f00d6061400c81b302b604ec0a589da94e70b8453945a585c22a8c07180b708ce26d42d28a9d81ae26022d2c26d05ae2a7454785a511e12a8e17082d700d600bc05b8467136a23c406b8aa286c30d8424d40478016011a55cc717045e10a455c4aa384da2a8c4c04a6d85c229b2564c28708692b1e0b98200958b05e4561c54f0b0516962c185a515192ac60ed80868e87119c05b45418a7e1d0c2a0457d8caa15f22c6cab10b1915562aa8602884b109421183d507fd21e62328467144121d643a887904012b060158abf803a2ada55ec4e908652aee1928082957314040ce8452956f02a40244a7f859613a453f4445888a01ba4a8c4e509d2254255ac223117915ee2bd80830ca615ba05bc2e1016d2ace18b849a94ff29fc21946418c821202553c3ed0295031e16580c68b0316040644a97844622e253dc223131917be054867e8b03003c0bd40c7847a031c51a85c687832a3c2c08a7b0c66168a135c3df086102de13580b7152e)) (q (ReplayFast.packedGroup 6 0x62c0bc47d580760bd403647d188ce18f22bac2df060215b4031435f89a21412199c2bb05310c9e1d9845f05f90a5e2a58a2684a304bc0a7817681e711bc07940e780ba0a5c54a80e711cd04c601b85c081cf236c16c80e711d60c9405283bb11b60bfc53185f30bea15e42c78a830bfa0c9c088811706f20d4c04482510946083428f84b30aea09d2073c29305b20eec05282ff0be617c42fd859f0bce17642c783270262039a193c02102fa2342098c00b01ae044445a80bf817e05ea073c293054a0ccc1978571014a1f543e880d70222045c45a80e700ee0d7c2a38083010204c40978327040a05aa54ac05d052e2df44f583bb015200740be89d102562dfc2f985f50bf6167c2ad858f156e008c01289370222038c54a806896ff0b6c17f4b7d92ee01725bcc2d9077600745bc4b7b87762de62e28ab692ef00740cec2d9077606742e2cb5d05fd0a5e02e82db0b8a239c461829301ba23ac1d6832501a622d41ac82968b8b01742e289ad01ba007450583ad064a034c0538b2912ed29ce17b819b033229cc03680370b82071c0b2840d04d21152594c35900ee2ca25bbc55b07212dd6015839095db2bb42ab4b73859e2dc652983708b8b017416d85c496df19041ab897896db0c845b5c3ed053d1716015801d014e171402443c3803a0f0a5b4c0a7010515b62b685fa96cf152c2f84b6580ee0d642a84a1580ee28525b1c0e500c12d861da82fe8b37166c3164b5f8be20bf25aec3c10bf52d6e095814096b317742fa4b578e760de25aac4310c4a18f25a9c5f906012c1e00e8b0696a328dc2d84b4f8ada098a5a6cabb01912d2e15b8a769487290c0a04b49803e21b25a3c3df05352cfe13185850b4e2cfa5a2c16302ba2d0e12985aa96830b8c2f34b3f9426031259ec87108612cee1eb8155026d2cd601682e500c117a62ee85e8966715b45854b2181522cd2571ca7504ca2a32528c2f314f9293e0c481769427003c0bb4a1185d62942504c4e3076e0de24f6c20709651d0e0c88742935f07f40d048e981060024024487380ee2c820a9c191149e2b7202ec153142221cc19288e912722824170829300ba26bc1cf8357052d24e601782b905ea2b8a474c93910e623a415c8299053612b401a815305e62cc415649399272054c508832500ba26bc509835705d60f54057800d12f123a649c8a09005a054c508805d135e274c02e80a5135d21ce43988e900760bd40a989ed05360a6415684ad16630c5c19649ed856e21ca474c05d135e23a40518153142224e401289d381d60e7c58a4873941221cc474497994a60b3a439c01d00ba21b44d7486f8cb629021eac0af161615b430542d7946e2c2a0a9c05d135e21bc43982d713a625e401a82b90c560a6c14c82ad055e27b4195832907e20f541b0849b05aa10a4509845d0316054c49c8b3101ca0bac03284410b7e15aa4bcc0d711d2007402e89af014a25e403b8b3b05320c840418b330add2cee15b89d2951f00740128ab70ab2155c2be8a37151d1ae635c805496730b1453b433d867a0a9259bc2c505310b5e02e89af05ae274c17a82f31272284c07580a5074a2cd4474862b13da06340888b1100c92cd60128b1693a7274c598c0d712f1274e504805d135e01dc59888e9014a0b1414c8321166a15bc0418a770042274a59ac05d135e2cce51a8b20942b0a4c01680e50a8e2852598c05d135e00740ce807700ba26bc2ac83d98afa2c820abc15707b204da597c09906752b1e0b38ac6852b0d64590839f146a0a52596c35d16570b9c2a54b2986e6020c593c5790c1502be1cf80ae964b0614036486d833a00ac17085c5866221b2240c5c509012c8e0f680fe964303a41ae80c4963f00dc01c820083b303e40ec4b1d86b203940628a9b9536044258dc35901ca2b840624b199462019258bc0eb074a2c565858b1382222c465448568961f00fc1004b0b85d22c2a547c0e5151e0182586c07701052c2e0758060961302a45674b078ab62ada387c2f30e1d2c161ce8370960706240934b018a9e153257fc3fd05612bf62b9857e81eb12a407a4afb85d203bc0324acd85ee2b3257cc4af03c92bde2cf8adc95eb17743024add82562b7252ec2e915e903d610b84c681e729bc0cc819b01ea03cc52e81650506071a57ac0ef00c12bce2a7857695e30bdc53a4ae9862e0ce21eec2eb07b92aee53882ce8cbb2b5430040af86ae0dca056c0af015919061ab8ae88c270e5402fc6130bbd0176069897900ee0174165864101c60b9c08c8abb142615fc538856900be197256dc31b00f5017e16482e514122abc474801d004a152409589d302fa017c4f64aaf857200d402a464180ba2abc49c86410ca6031c4f64aaf85d2017602e8aaf127203c44bc835d01c62aec53885830a9e0b3c0098293141200ec17a8ada95df024c04b801a95db28dc0304ae194e215a40304abb81a616ec4bc4aaf95c2017407180d3023625e41ac807715aa0314311859114e20b3c00980070526003413f8a09030a06244f6817d13a62bac218814108ae056c0e34a158aca018213fc067146205da093c12b02ed03b61fd82aa80bb2b84076886f10e6017449c82f714de066c329806b14ea27b4504803711d2034c149801d12f20d6403b82630a9615e431186010cd62abc50a827f024e027455d4aeb87be0adc14d4ae98732) (ReplayFast.packedGroup 6 0xeec36383d111070dfc14c48819366019c4bf807311de046449f80e501fa1a42267c4d7068f0d1c439434b831a0d2a033c0d300ce017406b887d099e21fe1e886c690fb01cc16288ee80cf01cc03388ee8c8f00d417682bd14bd18862f88a370be6167c32345d197162d7a2e1c5950b41009e01385d104ed16b616d8b7e89af0b6c5c64475804a2c2a18ac023156d01f653183c10af223a2039c47500ba0c5414d83df09ae283c149802b05b221f44ec801f025601cc2ab85910be201240a182ff099e25fc03e8a1901ba2fca03ec35900fa1542267c0d701a628641da89b280e711d402e831505360f7c26b8a0f0c422d5422d887d13b204ac0d4801f05b200ac1498a3714aa17642a5854502ee05ec0ee8355099e0304039814f0442094c4bf80d1044e038c2e180610b5a064a310c87d13b2007c26b8a0f08ea01744f986210bd521f618a8a7689af0c5414d83ed03060c5414d8299095a0f7c23a805d110621fc0be89d907ce21f450d82f308de03b41fd831714f2126c52884d7089921f6095845b0862188c52a817715ba2fba18ac2b708ea01740218a0f00560b6435c89f30fa217cc2f8865b0bb2077418a82a48c37007c2f5c16117650c5602e8621141e0b64149887d1102060c09c854b086210cc2648315093e0f4c2f5861b07c91ae60d480e688eb0b0435c89f308ea283c570c47b17f111d635c89f308ea286c0be89d9005611ec18782f115c224fc57b856497f30bb415a830e8d731ae41608bf1053627641ef801f02c229f450d8bf783162d6c0db85950b6929f61608a4c8d73115c22e86b914350dee194837b14f92fd616e845b06012fce05189b297e30b0453b4bef830a1f5449f4ae185e224fc5708b0b136511d623a8a3897db0a4c1ab82e10a952fae0158a6697d30d5c1bb4be786e60b6c5ceca5317392f965ae8a9897c70ae414c4b0382c2009400f8b0300952f8616f8b60960715642cf8b0295c3037450c82e900ce23bc069802512fe03bc5708b72979b00945e68a1097bf0c5c19b411f805e18d41618b7d023e0152595c35716552f7623a8b15858628e235cc2c11471127652c85990a9e10c40d6c12b16b606b40bb427f81d62c52033c2c704fe0164033805484ff0b1c5268a1b023224fc17586b902e205f423d805713b20c4c011812b0322048c13f80eb1365019e01a8a0f00ce26cc1638119127e293450d817102da27cc24e89d880cf0b1c08c893f149a286c069897f00ee2f7409181e900cd2f765268a1b062611ec033c9f3031a019a35cc2c70232293450d89f3127e06340d186a0823300bc31a805502321ae224ec18d08ab03ac10b444f88aa0b4c2274101893a040431d4b4d84462d325edc39b171618040d84133807e04ca533c2e114cd13ae26584ea893b12740e44b659226088c4804b1981de24fa254c02116c905e652a8178842f0bac58c8adc834b085c25481a483c712c40f14bd98c4a10ca5ebc2610e2d025e02b8097158d2f5606b80fc80cf03bc2de8a3300cd087610e820097a709141464bd1875a0c0a014c12b1495009e0138028979f00ec00d4b5187ba06345a84bcd96ee159a51dc2e914752f2e3218b5196a206da5d9c02b176618f210ac21503bd2f260528110978f04dc00d4bc58256110431b8176978700d402b4ad787760bf211dc22315ad041e061810704752f06192835081930d640644bbf83321f525dec5fd0be92bb6576804894db008c5364bbb804a2afa5dcc51b0efd18de2d38636976f076c3574bb585be00941808bb396ba012a583c63d160e17d22d5c24f0b552ec601784a0975f155c51b8a6c975b0eb419283730c0228d406442cd859a004406482231757160c2a7817a8193088c0644ba98426077a3d6c39b0f590fd61e983f4848f091c242445185ee06642284ba785ba116c1814ba5877602a45c942cf84460b3c2f28a710a9e16025d1c02f0d7218d2599cab9005a2ccc2f14ba180560cc430982a497330d640624b43873e06c61ab81b08987119c18186250861094612884c283bb00ac0ee4b0f81e2194a52fc055055a02460488a5e95ff0eec0548b99060d0ee65a1817a860b00fc57f4225807a2c3a0b5c22502d507861dc8304805300a40f04b9f95122e762fb82fe973700941c84b9996ba013a5cbc03b05ea0ab2076c2f301d92e560fd81ed01712e4e01282df0b8b17140244b9185ba11841804b8f85b22e361d482fe8cab0b9432a4afb85be0bfa51dc0ef15151e5e13485068c43119c23189f28b5f16bc310408b811e022c00d479385be018a2b1c2df004a158c0314447888e0aba385ca35146e0ba451d434794e217da1a2c095003509e613c83450e0e0d0c3854345868e0d143cd42798f261c141a78796835706ac0a6827880cf00b4172806693db0e843d6c2db060918ee24e89ec83f307e431d47a7804a012a3d2c03d055d1e8e0dc80b714ca2d4a27ec1db0ed10d2e57d8341946616f219fc33f09fa0d2c1a283410f4d0d2e3d2834b0f5913f61a684fd068e1e8a5c5c2dd0a952e262338302970f17cc5b04b6796ce0c0a5c2c5f306012e0e1ab82db0bcd2e0613281a096ff0eb417f4097812e023402a4b7d85e20c325b9c3590b752a561928640885b10b45b9460b8b0a182a26ac2f71519055600d8a6902aa0802269c4d309aa0b52154c21f0171095e12b82a8944f))) (q (q (ReplayFast.packedGroup 6 0xf3a356ca13010517861cf8a2a827704ec26241ab94b217e45e841a5850a071a00ac1ab02fa005462b85e102fe22fc22d82a10872230c0ed81e1119a11e40d245e18bba00522cdc59b028510f65c18208835700540be81ab08b608fc21e817f18ae116c11f8a1911d60d5c631443d98ae235c0bf8bfb11a108fe0158b06834b069435641ab802a05f40d5845b01be0a8462b81a901ae2fd42f9865b0ae208fc010843d00ee10c41ef829f01ce0c84558443d943222d211fc2e305262aec45841ab8426005600a817d05c60a4c62b88c7107220f44cc802b003a04ac0bf805d03b60db44ad80d7137a0d5c2748c1d09c2154431185910b8e01d461f813d035608fa1b6c12b152100560be829318ae17840bf805d002a2b4c47c401580ba0a4c53881db0146007401582e3054210e40958015039e2d64044832105320a7c208840507be02cc1e481a50df61be460181430dee10f42c8836d14aa2cca5acc02b05c60a4c2b780790bb212dc0ee4a7195a627822f0c17d18ae037c2f08a7111a9178606b805d05c60a4c60081db014600740158293025600540e78077104601e40448321053e0f7c62085e117d5084e0158213157d0c9e1938625187d177601583fe890f17745f543ff8722084e5ae8bf482d7076c272816a834b079425781a503ca077c1098421090e07bc1ff4a1988b60b8c1dd8a1905fa00245ac4a9180ee088c2a485a1188d29c606f80d700ba22e42d1c1db020f01dc1118c470b42168c2b98a711522041c62d4015802a316a569c4e915a531060958a590b32153c21a8143187308dc62345e98446311a2e6c29306ae15de2f48bea886f138c61c416b9882173421b407983b604ac01085770ade16642a78545028604f4093817b00f201d41f083e302ba058c0c7816a98d313a41bc4ad3965618045694c678c461312612c11f184931962cd843095e7316c579817a94330eec05282fd1432316a1cac39510e51cee39d8a9485a30b440684c638526116c5408c1d0be131861e486c695872b0c54f4c5f83b6088c3b24c5d8bf22a021cac3950c2f161430b4c2585862e8a2eec5dd1849316e01081db0101316619887aa98af00bc43e4bab86ba088c0958bab153d31560ed8142989f18942624611866203a41ca835d0c1e18442be85dd189e0312061cac30185165e04484f389e6165a629c21500b12e6610d80b4945b03945168b9898a30d641bb4c4f8012299a022c13d0012011404042cb84460b2c2c047fd81d2242a24dc7fb0ffa126a626c0eb16692f0e10f80b483c3113431281e0897712fc25d8422857b0af45e145c18b82071a625c397062508460e882109893156c5844c47825605ea622c223188705ec00780c298831394138823e986b10ac16a47a586d20b52226c4e518690fee2fc8bf484cf0fec07687a5089a099c19c84910a0930fe2718c34987b294c1bb42b1806a0ac261dc49109dd30e622c842e95db009457644bd897a113a61bc35706e130d622c8432986711f41e24197813e06aa01fc47905e60fec01f87a5032e0592618c45b0865131622d8430807f11e401f43c5878a0c4a25ac5670bba109a01fc2f307f61c3c21187a5007e13141008197832e140422742ad80760ab221fc4b5096e10fa617c3a518152b4e1cf8ad282f3088c0bc421184220802616c03b05ea0abc0acc7d502b22e02513c223144d30ae143843696bf116c16e8b5e96b32d645334c298c4a0bf2613c18b02561382563cac7015a0162612c5f513d9308e34c82b28c0f028c0ed8606984309bc4e04c1f89d215522e4c45d0b913076171854a983709b405281169833035c45c429789d20a5a60bc2d509b208ba328c26d0b9113de27b8650982b0d741674c1386b22e2a2e8c3ad06b217424d7c1fb135d05de52a817697b70d5c5ed4b4d86ba2d32562cac5018530461398100849307440ea814a82930524109824903bd303e06f8182981b07f40f780b498170cc41ca411381d2044a604c359059d117e17a845e835b153c2cc81ac980f0d641b94c058b3610d22aac1170aaa0de214bc45d052d17362e6862c980704ac2a58591028530064b28abb13312ffe5f68bfd8c022d0a2bdc0a310e601dc2bd439581d20d741ca4abb86ba2aec4394bfb968629ae2748a6a97e709b411181b902f216c25c0c65317021f52220c18b08812fbe12e828a974300bc5344b33824e278222fc4bf098200ec15941e185ba117c0f04b1985ba0b6447a4afb85ba0b644dc4ab990e622e2523c2db06ba152a104c5f30f5906ae10481aa942b0b9450a42178322085a43cc2e117411b6e1728b32864f0b7419346d988ba21e2204c2c7148d081e01a84088203081c08042cd80260b32213c2e51571090e23e81b283c7090c0f14135884e04d234cc4c10d311b1636c86c50a3e1b6a22ac19108a92bde17682bd061d2ade1dd8afa94bf11742204a5186ae0e52133c2670899286e2b9858a802b13cc00a4a198af217ea507c0a3010127ce15c829a93b30b0c14d49b38042050a204c2ed057a0abc187840900ad25fe0048589127f15c404148ef874a0cc417083948c6b18d45c08bb09103087c263487d858a291a08cc2df16fd01ce1dd8bc880cf21f4033897f00e623bc44080dd143224fc08c8b1907321a4408e86c6927f220406e8a1900ba0eb41e386c6910326cc440805d07a3) (ReplayFast.packedGroup 6 0x1aaa286c5110a3214343c746a78a4e145435346ab8a22142c3c546a78a3e1f0234ec50b0a261e1234bc3a51791178e0778b7314662cd21e0c02b17d6178c1e0839080bf299c02f88ee8cf317d42ad8b9a8cef0324300465583322b6203ec32500f9186e22e8abc8c2702cc33a45a78c420c02295c5f30cb62af2223c4471471149623383068a2f08bc26d8c16863b039459a426585d20cc43098654811f023c13287830a321eea132c5170a561e42047c5270a4a14443c3408d811a023c03540cb8a161b0a049c09301962b6a121c2f1048501b6036826500d5025618e809500f5131e25384c68b0316142d3858082d305a434445eb80760bd415740c58afa03120ebc005149507560ea81d7179d166e435884b04fe20722b1c01d014e158a2bac6b30d5608dc369449b891612641f682d7865a0a7a022c00b00890b2654381b684ff074c0e8827e8297062c0c4880482130b7c31087d081a3119c11f407f80fe060406881a900fe29a40fa81f303ee0424017819f01aa03ec0a5882b0fea20440c480e50d15052e084802101a229a40178a190046052c3fd82df0312190c0baca31024d052e068860305b2119c24e8b52821301fc53482c90296042406f8840821329a406881a900fe0b240a581eb03ea05d408480df0fc1042606881f703d602c408442c983ee07ac05880d110561f2c0518467059200ec11f884a859306a40fa81f30fea067c0c48678829707ac0fa80d1035205d453481f302961f1c0b0801f08ce2ecc419803b033e0b5c3f8428988ce2eca0a5c1f703d602c406881f5035205d403f8a690046035408487c502560d6403b802108ce052c15b8a5b0fae17cc14982d90bcd052e23383b505360a741ef85450592130a084c161015219da03fca6901a20a2403f84670212286401780b70ff2188455b410981a201fc2338a6900460424435803b0ff206242ba410981a206a40c1807f0fa6119c14481d503a22d543e883df0bea052c2ad815b009e02a43e9407f81a20a240d481f303d60a2c249848b03ee074413681090d4e126c27a83830d7602c403f867e82130344144826d035207cc0f5828b0926122c08484f50937074c0e883158d4e1ac411b86c2821329a401780d104da07cc0f581f703a6074406b80fb016a1a9c358868f0cfe08dc08486c307021af216bc1890d2d0a2641780d1035207cc0f5828b14d2008c16b882b062a20cc01d87f105be1fc40d481f503e607440cf828903121a7c119869c862b119c0ea81d303a22d543e883df0be617e414d814b0cb629940ad841d086606ec11c82350ec90b5e53480d108ce126c068882f08ce0c5421986270b2a076c16b800f13650c5627483151081126e509802f00761f1c30d8832862b035c40580d108ce29a4010807705ae284c017803b0f8e17ac41942d783b6008421886270ae616540438ae50642058414c82c50f8d050e580817a8217166c21a40d181a2042c538814305ae05f43fa83150be6167c0bf87f9093617a43f7449b8ff2124c24581d101ae200c27a882c862b125c24c848b092628645c7849a85af050c24c81f705ae116c4028315056e0ce4076431583ea07dc0208a6885af050c0be87f50f86007c0ea81d7150217d42ad83150035050e0a181d503ae0b5c011801a8287050c2ab85f115222f845dd87e09523050c162848b09321a62545c12b0d1b008462a41438d1a035c54585570b222e6c3e280df02fa2064408812b0042076c30181429517035c16f8a3701d62cd4545881d14321f12346c68d152128b651685f117c12a4605e8a1582fe0382346c1f303ee02f407d80df01ca074c548868d02fa2864111884710d604ac0108a149523039416f8a9104461f4c5458569151201ca548c0e503a61a32516ca37146a28b2538c10b01a207ac0fb817f02fa29c41628171016a0162538c82b105e29a40fa81eb03ee07443e3804101720adc522c1db014e1bca509ca6903ea07dc1ef829b058a0adc020482d89d22eda344c1d503a22a9a085c0d10216315c3e3849903ee0ce416d83a105fe17c42ec8beb10660adc5cb467d89d21a2213fc1db04461a92085c0d105f607cc0fb810b01fe29bc329827f01d2209c00a881c84ff194c13f8c5703d607dc05880a30ce909fe62b87e9002a1f5a085c0d702161cec2d6410b81a2315c3f083a905f607ac0fb80a301620f2434240d181a2284c5d087ce81a320b450987cf1432216c33e810b072e07cc0fb81d303ae1fdc08180eb005a2cd42b28a830afa21cc13f881500fe034406b835506e6218250cc1d503ae2912509c82d014600740ea81d70036008c02485590ab615f42fa88730b5a205406b886090f303a41ae8878919b00745d24699865a0a6233ec82d03d607dc0e880b509d7029433d410d894613aa085c69910b207cc0f5828b105a074c0e8810b10c20ed435986ab04661af2085c1f303d61a64145882d03aa07dc0e981d701ae233435986b102160434346867d003603ec01780b0919b1a6442c80d70446205234cc0df105a21841da8699105a07540eb801b01aa008c40a8077005e1fdc16f8b1a8d3320b40f581f70f9e02c41fec0a30d09032651a80c8855b00ec17a82ad055e1a641fe8bc68e0f00345c542cb8b0e044214ec6230c0210c41b983df06420a7211dca35059608ea37dc00d17051be6383870908f2)) (q (ReplayFast.packedGroup 6 0x124c24583890e9a1d2c29a84f50e920e0c1a48746871308c40f981eb0a6214dc29e828b0eae1d5408d83890e411b9e11881f303d61ccc29c853d0516074c0e886e70e6e1ce41a781210dc91b9e11b873f0e8204841a786e68e67074c0e88735046e1cf22cec1d303a216740e981d1046a08e4399447f82da11fa321c4310f7a190a39dc2b505351ade06e82d68d5f122c24c80dd06591a8e5d087fe8d2f28c43c9464594aa049a2d3c9870586220a16bc48b09320b5a1b3c29305ca0d9a223c2cd18110a3e15a844682db0a3c0b6449b814e178a236c2df0b4d0a3e03f846f033f037406d849b030505b6237846d08d605b442f88950fb629a4011819f111e19ac5bb8626833f1f6c44a885f03e607ac0fb80dd01720a3c40282730bdd05b60cf816d0d11067e235846d08de115c5d0819e8bff036c0c143b397da188a0cfc19f01921fdc42f82df00fe037443084e307662f64181419f95be067a2eac6af04661ada0cfc1f503e6067c2ea807f01ba17fc40387fb10060b641d9866b0c4a2e222ffc493091601fc06e84ef0bfe22340c4888b09c61a8a2ffc1750c42215c1d988508bab221442787ff02eb06240ba86448a8f0adc076842905320a6c18b85a48183167c09585e70a8e03040bd45058baa269a00cc4130822006212fc25f0a091236246832c8bef097412d85de8bc70b7c3b245df805e01a22eac39f07362692266c25d01fd10ee00a88c484af13342ea818b04ad0a7600e832516d1047e14e89a1023e236c06e89ef01a625ac00e8077014e0c94041856f146a17645b985bd17d6038c495865313d50f466098c66823f0a744d080dd023e27ac01a87d105722f8c4f98057062e210208fc11f12560a744d080dd13de034c2f1896a823f0a744d080dd13de034c4b583591272047c4f5805d06620b841cd86bf07a2180452980e30bb217b42fb8af105460e4c3d6843b13e10b2e072870b059515a651a85870d2d0a7614e89ef01ae25ac2b480e906ba21cc2be860f11de27ac186c2ed056a0ccc1bf830c8ad30a744f780d712d601741dd85691256039416f8b9f00e515a602e83bb053a27bc06b896b0ad224e44f582d90f4a17fa2b4c05d0f4e236a14ec56911b61cec02e829d040e27aa14ec29d12560996075839f06ae09922b4c29d125603ac1cf84750ad22a2451e429d8e7601741cf835705e2309446d85df061e111c22b89eb17da0a72223c44718591cee16d873b16c10ebe27183ae8f8303ac58b897f0d2d17fe06b887312d5111e01d82ed088e1f522efc5df056a27aa2efc0a917d60cc42ef85ff0f81188616f8621171108762cf85e703162a8a046c2f7005e066c02a805700da023410e46b98a32273c35c46bd83521af24e7c05d00762b34476845b0faa06144e7817d11a22f141f882b70bd5273e16e82d911da2efc47349ab875a2e741bc4145876a2d5c5b0413f8ca601ac01b833a800b0514002813e92eb15f42cf8c448f4b15f43078c0a87b30e941ebc35d00bf03a41708c0b00be183c00483d8826f0f5c09b45cd987a18a2247c2e10b990f6e09b8495091e0f6c3d244b385e20b520fcc1f9096524d62c0862c91cb31945ad458d963a039400181110b1a2c2243cc2df145903c60788a748cfb2e2c5af430986ae1e445fe40c98612032450080d312ea01dc06e8a0506b2036c5d680668193032418480d312ea0374502811f126a1acc17480ef006a0e644fd833107a1185e57a8a948193032447243d196e6185c52840c9803a0c2406e80d3140a036c4ba832500ce01dc5b480c90add0c261e889ab014a281c47280b306122fe44fd8879139e25d406a8067140a121433e49cf93560f4450388e506122fe44fd8879140a0c940158293003a029405e8077161a03842b781810a8a04ac4e7487981ae25d41d2887886130f441848a1385820a62184ca0711ca26ac190830901ae15ec4ba4309940e02cc1e880bb14260b0414d84ad081e0cb424a8319062e09e41848c34942711b41e84a0787a20b0c14c8a1308da0f444ec8457184a24d41ef8a0717e2273c519c4310c46295456e4a1386260dfc1e543d1940226ac1e888e5014602cc4bb8681056e27ea1e8ca0113560b141e849b386fe1b1a474cc4f174d171601585c48ed30074624860486cf00b4254436586ce0d942d241f983f211a23a8c16108c21d42396c3310ed10936127824d0e5921c601a82b9155e015c3db8841880e0ac226bc5f109ad20ee26b856d161520ce149882f80562b9a3d3c0e90f4d1a7628a869c821b08dc086457b803a15ea415c29316811b6617586d8900b01fc41d47f5803a23a23f8c2ed0bd61004187465f85862f7423d840902e2197a35fc3ad0d7d1fbe59c81828fa32f8c4f984ad06591f0e077835d0742099218eca3706391f061cc8bc08f770ba451b854b001a2c2a3d3c8730752028c54d4791852630723c7c303064228923c5c2c50b961b2654984130d911e1e0b08afe8ecb0c045ae8ace807f0adc01f4711803e2e92369c01f14861e9a35ec1990faa039a098cacd033604c22e2c2d90b8901f600e83ad014e01f235dc87114811ace4ec82c300ae0154091841306251ac61638a4c8d5709cc03346a785da0ad45fc830d08fa0f2a32fc033006201645e184248a330bc423d865e8a230b1c1e2c4770789006600c80568a1b1b1428687110d4e) (q (ReplayFast.packedGroup 6 0x3b615b829b053201344aa8161007a257422e80ed16a22402076c95d009a25543f885eb12b6101c2008750807b0adc38780ed007a2ba20e8c1751201013602688af02e205f44a982c505320a6c02c832102fe0f7c04e8957036b04ac0ed868d0042165a045c08b016901360be804c82930f0c180404d92a606d44ad804d08b605220d2c02507fd05260da895b003e010c0bf895703c2126c4af890108f200544ac80b3056e029c384404d836a256c4a9804d1202257400f804302fe255c23780b3014e076c2b185e30cf60614231814903be06944af404d92ba203c40582f702fe01341ef829f01c201d61bf837d07060e12026c95d03321f544ac829302fe255c0958acd0046016c00f81a910122034053868d0b22166452a85450abe049c0bd8075168a01320dac2c108f60a640da8312838b0cac1bd41b582fe0dfc070416d85820a6a066c4a7110102b6066822a8137026c1a2405780ae00cc0188ac680af015402b8167015905a603b8b1c82970104086410b8526291a07dc573019f01dc14e40b183b619ea020c14b0916126453481690162284c020837f0659010606781f503ee0c4c18882c305e20102058c4930916074c0e880b101b603740be805d111e13d442780d309d2076c41082230ecd02c640280fb18ae1f6c0be817f109e0174095801f01622084111817b0b4215cc30340b180ba1f6c4028493091607ac0fb81d101ae223c27a80b109d2028c0ed86fc81f705f4427812b02fe017407d80d7111e0b5c274802103b60f7c08540fb8ffe20140f981f703a6074441080fb01ca088c0ed872282d3033c0b4817d02fe2fe4447884f00ba035c13f882082d305f40bf849306d6122c27a80cf03a22fe402e882d109d052e245849900fe052c06d80dd01a605a40b687fb111621ac40e819f85be111a0b4c07f01a605f406d81d50b3502fe03b80618256154406085490aca168405f8060829705a40a58a69004601fc62b82d9052607d40f981eb03ee034c06e80db033e0924119815b036a21d460a8824836b01fc06d80d3036a007c0e2881903b604ac5f6859102790926249848b09ea033c0e88249036a071440c81db09d21dd2124c0cf03ea07cc0f581f703a60744428887518be2092119c07f08b6118c11981c51132195444b41c5838a06d2119c8270caa20a20e2c2d9052612a20dac2d90526211c6048810833f1f143f084a90f95052e150807f03ea07dc53482570081043608688450296217c03f819f10b60a4c16c80d301ba2054430818106b20b3c42c419f821a2d2c422414b821a2fc4422410d821a286442d814b10ce04340cf856517421d0c3fb419f821a067c5d087f6833f167c0a58add10cd052e0868139019e2c5442f85ff00fd0436086819f10bd0436067810d17f2216a086c3c10f9d033e0e280cf021a052c23d847918ae09240da87db110a213c0158293002a007c06d80d300ba0db441041b580fe0b740da82328493033c0a581bf0fa908ce53480db01a603740ea802310d62074445884b059a12a20dac07f18ae0a4c0da87ed10ae00ac00f80db01a6019c1b68828836b0a4c03f8c5703ea07cc0f581f7064e06d442887e1003e00ac06d80d310ea0db441241c582d2033a0a5c0cf08f6052c08680cf0926122c0e981d10ffe06fc0e2817f00ba064423c889509e213943ae875904661d6a0b6c2b70d3104360b6810d1122052e03f86b708220922086c47b019f04340a582f102da125c24981f503e607dc0d0842b00de12cc067834f01ba03fa1a7c14b021a0bc40f9816d03ea068403780cf092612641b4414b821a0b040b681f303ea069c0a586a086930b1c350414b8296219c0c887f684ef06341758bca821b0434209841d0535095e1628248849b0b74311860d146e063436c8a1100ca0e34383423b87a6187430c83e4821b04340cfc19f00fd043611d810d049a1f6c0b08276849b1a8c0b6823b112207d40f9805b034e093412b888e84ef1a244274257831a016c0f981eb03ee037406b8805016a208407d80a501ca1b72126c16d112208ec1b58a19110a28fc16b856507be21ba124c6af053108ee0b6885f0492219c03f823b01ba218211dc07f09d230c43118a5501a608ec40a42498492217a0e4c0db023d0436086885f0392092608f80db00fd0726086847f0926122c11881c910c213d427482488393217c0dac0dd00fd043623f816d08ae124c24581d1021a01fc0e48231036a037427a859d04921ccc29c853d0242076c39c8737069e1b92124c59d07121d320dac24d00fe062c11884930916037427a859d036a16cc32d8abd086221441ef8248849b1a2442a41c980fe072406d818b10f5072612b81c90d12211a0e4c25700fe041428481f503e60a040d081d303a21cbc126872b040a092c13b87310ba6128c2dc81c884af01fc06d887b05ba0084534802317961fe45d081d50fa62ecc435410d821a095c249848b01b601742ce80dd09e9095e086880504da017406f8805091607ac24c81f7111e02d419680a5064a1ba2086c47f0692043420d85390e890436298805d02da22442848457091612640e981d1048a1cd439e866d0e96132c31d86490c9618bc086836b04ae1d3c297874906de0cb43a3425784ae06d459585b08a630174122805d04961d321a4c47f0dce0d2429c85330e990d2623f86e70462) (ReplayFast.packedGroup 6 0x35445f804d025612a41ac8023164a1382142c0271192231446088c308ce0ecc55e41ab83562af2121c4670bce2e1210ec0771589082657d82850486268c4dc8467041226dc06b80df009a26b4513854f0bf227b2104c46706ae0874104424384860c1e59c8c0e84870a4c12189a9134e0c1c02680d517b6047a183c60307a1090e121830701aa1fba183c4670526013407081810ba20a4c4cd835d184d090e23382930486270a142cafb004e232c4628293050a232406b80df009a230c03b8388850b2304233828517a10bf62a783fa850b17cc2f8865b18262af402680d5118509f61ef825f980a2a2a11bc605046715cc0424131833211bc20c8451089e071c214813104bd078e23184e517b218f20ecc0d5009906ee25f84bc815b066417b85d700fe05fc566803708de0bec0564187970617ca013c3c1004d05be09583b9024d056e2338486827b156c5ba40ad8262071c0b2850107921502025c4e9086629fc6144027804e24540dd8997003e029c1d08b92804f04f4013846f0376265c00f883700fe06645378acd02fe066c0718023135a02b423189bb0262071c0ad816f009607642ac8975009902b609e802714de05fc05689ad08de1ad4111804d01ae061a09ec9b9004e04f40d2891481db064434b8adc804f268c41888350376265c0768027136e007c2338161176a245417b8837008601fc47283df053e0ca40e2832b016629e405382d5009e0d5416d83a10aae199c2a54027803e119c0b083ad004e0c1a076c4670376265c0b08afb01d906ee0f1818780fa26da013c5f30bf217d432d8a650ab62af433581b70376013c02581870416009a0f1c3ed053e0c8406f81e102fa268a0f0c0a708ce02dc18085f30bea07062b8855b0fe904f617d801502fa05fc4cb89ad003e07041ef813c838304ac26281bd8c4e1654346413d85f6005422d817f135a05f44cb81bd05ba0a6c14f81e1137611e40f1815b0382107c09e85f305fa0e5c1d68543070626da09ec12b0cb6164c2cf8c31187204f20f1c2fb002a07844dd847900b608cc03f81c7050a09f458f82fb002a07844dd8479038e078c22d899700d2024c00d89ed0742055c2f984210cb6167c29d8c31188e08dc3b841bd85f600540cc8afb030a06fc0de817d02fe265c4d6812708b629542cf86230c6213142268c31157a110c1ef89bb09be26dc27c829f06fe14fa0f5cc570876232a0e7c18b02c207aa0e6c1cd039e1512245c4ad156511fe5f8818288db0adc2f583f90559109630585ba86871dfc3bd83430ef1022628785150dad02160448003010910760f88aa4883700b418e427597aa0f220d7c1af04e9092e125848487e7062c0c8892e82a3315c0a843e598ae1ae21e9c2e1185d0e16284838485cb092c17243c385860a62022c0010089099e179826687130b9c5a64387897610921c2c2fb14c10e0600e8a0e86fb007c303437b81de01321b9c4b103c90dbe2ad8bba86db003c09e436982b60274029434f82560584419434586b21afa193c8fd11522b34470431d85d20d5c568431185320a6c19083df18560dda12ec2d906a22ef417f425b84ba096c03742e5870214d4242428b87060a42090c1210a59086610c81c1051509d6127827480e32c7c03842d789ee0fca167c64d17dd05465d881510c690b263d987b50a3e1e0214ec2c504ad025e16280968513130425f82aa84ff0d84550410383e207b4081421586ae138c58240ff88ce11b202fc21511a203fc02e805f00fa275210ac62b13a20a4c07f805d00be275442488470b960b140b88a4907be016410a80d304ae25841e889d6842b085402e89d5075a022c10f887f0d521b2c284810084870e6c1ab8b6681ff017c4ea832501fe090c46886a703ea2742121c0ff1092191c32f40ff80be27541cc832501fe234462b80d3123e25841ac807706e6180451a85bc81ff017c4ea80d312c201ce06785730c0a2a5202fc0ff00be247c08280d712c201cc02e824311a2191c4e882e505262aea039c07301ae2582039c0dd132a090c468805f123e0394315807313a20c742c3424380be2a3c48f405f80be03fe06e899480bf017c02e8c5704fe1ae202fc2f101ae037402f89d10076194c03680ff01320ad45cb405f81ae25841ae824300ce03744ca83ab00bd09fe051801d020a010c17d86bd13ae0b7400a89d101662dec0118025123e2b343ea89d7037e116c343419d803e067205fc021017d09de1cd835717cd095e23781710ac2015a124c16103a1031651d80ef06ba01dc062856484671fcc22f8836836711c40d941f780da03fa0facbeb15ea19020f9c2f700e903b65f28300809b03b44a98bf112b607d445781f312b20b64026802b02910136026846712a907d60768b3912a507ce15b80ed14ee254a0f5c2c90051077e2f9859f0051074e5b8862883a311745a840ed809a2554076895903a222bc00f816103a60a244ad41d381da25640e888af005601344aa8161058205b453e895d08ba09dc48082f1061e104c34d41d183a625740768959009a2554162880f101602340e841d38b960f7c162829901da2564149804d12aa117417181d312022e8c549802f12b6104c02a84c50f6e188c52c8b8b0f2a17e41c382fc83a703b44ac804d02ea2552076c04d12aa0adc14d83df01da22bc1038adf12b6257426286251721))))) (q (q (q (ReplayFast.packedGroup 6 0x84011802b009225ec0ed8391014e15642ab85c50ae2176419e8084809300ac01082d9052601dc09580c1017e050c419854d0ab217cc0e5822302c605742a7804917ea21dc04f816e8047008414988bb11d601dc095822302f6050c17e8023005a0c9a0adc13d041225c40ad88ba841304f416c829300ee0824121802b003a056c4e583ed053a0a7a121c8e106ba090a104c34d01b608221a6c0db004204e403b82d911c223ac23381db060217cc2b8808701020c8414f829907d6104420a81e5069a1dca14ec391014e0c845544209803a00ac03b829302560d3c1044227834a280a104c54d023e153c111817a827b04f450a813d04120f4c06d8c5702fa010416c829306ea0eb41f081bd10260a7411343e190360a744be43d3827a036c0be820907c20f4c03e88b087c301f445a43d385b213a412f83df053e0c844d541ab87ca228a09ec3e1027a082459c83d2827b08240c08b3905b2119c18081ab0bea04f445a43e3876a009a1b6c02103b60db40ed8ae487c30a842ff80d087a701f44594375920609dc4834353895e0a7a104c2d904122dfa13bc5cb058a076c1f5837484bb01dc09582230a9215fc54f4229805a09da113c05f181225a2068c0d1011904462fd858f0bf2299417b8110833b0eec60d410182021c0c63440d181a2009a080c4e9085d034609c82d907da2ce414f832107760bfc2f985f50bf615c42fe858f12ee06741dd82d905fe17cc5418c690bea17f40528a09020203420cec3bb053e0c840be813911c2029460d8353022e3044042410182020d4a0c7c3df11d102360468027031e1b6c0ce41e3845213720cec19d004e0eec1f0419d804e0eec16c82ff0be217b40f1819d04ba0f4c44d80d5044d09761dd82d905fe17c42f685d9033a0cc453383d300462b3405980a504ba0c8414f829908220f8c06b88b287c7119c34341e3804e0eec0f183e1858a0a641908331014a09720f1c3bb05b20bfc2fa855b16ea17cc2be81e2844f02cc0c380a5044d0da62be859f1885078e43980d71161063e04681e3075a078c0138421031d0cbe5d385f30cb6084e30184c4831f009c0f18213033a0bec0598369014a063c00a818702fe089e1fd88a2831f029401082d908b60eec5d385f90b7e10fc2f9859f0ae2196c3e68187087608c4623812711d230c4265818f07be0f841f1829f06422c3412e8227065e120221dc11f07f70794058421383c6009c10983fb0843172c1ef841f877623a21fdc29307762e9c2f880d7165a22c20f1c0270db6078a114c2290305078e01383fb033a078c16283bb13660a62201c1a9181d078e16c83bb05fe17cc2cf81e311c605fc06b88ed02562ad40bd41e385b20eec17f85f10bb217cc3f387eb03c50fee16c8027124e0eec17f85f50ab62b0446c8c57181d0ee61a080c904e2047a10cc5f704310da623380290a9e3172056cbc3070d023604680ad004e0ed417d83b8822300bc5468a75030a038c0db836902210ee61628c60811b009c36d80ad004e01fc1dc82c50b960fec046893102fe06f449d408d98ae1b24431845b011a280a1fdc5cb07be0b641dd84c28773249462b89cb08ce1e2a0e6c1cd02dd0d6e274829905360c841ef8ac918d10a8e1498357169e3132068c3b5064a02945318579010902b6056802705b203445c341df833206ea068c293170502b601383b9004e0bec06881df033a1f94454801511fa05fc23780ad11d623fc24284e508c61b520efc2d9004e0674470846715ae17c42ec85f30fbe1f8c16c802703be0ea40f1c33105460b6414985e706b6167c32d846705b20a4c26184330bce09441f083e3099218ca068c2fb11ae214c49280d1002a279c0bf80ad13aa078c4f440d181a2272a1dcc02d10750d0613686aa8233100c2e541098736271204bcba918a5009e04b802702120d040be80df0772046446243b981ae013406f817d07721f0c4898b65121e04ac301817b07a3170c54543b985b20a4c44e88bf005a02fa1a0c109060e0d021bac1e50d510d0604b8027113a03fc46042778682297208cc997037a26b2084c11902120dd41628299064209da1bac17f02fa26c44cd81bd83b605c416285cb00b20a641ef809d06422a2c2798084821306f416f8109134626dc1ba818101aa265c026812b03120d64270800d15a104260de8375030203540268109134e0ece1b3899286eb1fbc08c41bd8232025c48c837502fa05fc48789130256180c27481bd08690dd604b811906ea244208cc097004e227446281191191061e19583eb053d0466149818702310eb63a1856d17e90e261d686208027004c632814086eb025c48a891905b2180c1d684c2841317cc541834483d713a41884097804e0bec04b8c5703d6231456682930046082446480df01ae05f4461804d117e0a161118077025600840a14209804e025c62b88c5041205fc461420989d20d5c1cd8bed0c020dd204bc209050a2bc426a80e3030a025c06b80df009a0e2408f821d844608721c4c04d030a038c17d80c707120ee459f89ad0026004411180c3818605ea1c4c35d0099025e104828515e2038c17b8ae3005e0e2406a804d0766025a1dcc29305b22cfa1d9cb73146a18041a2409780fe210c04b43898fde0a16104802700fe1f24142835583e62dac6074285804e231416c829304120bdc46482850302) (ReplayFast.packedGroup 6 0x26e5ef833b053e051c04d4121874a1e62032c5f7024100160328005056e0a640a0803d01ba0adc14d83df169607040ea817306ae0b5c0d641c191aa0d8c47d41ad924610b44a5417393c228a4124894882830adc14d83e7028205cc06b80fd069e1a420b9cb4b056e0ab20a0c2b7053200f40a08173056e0a64190829b07be2d2c0ea8307004a0f542174173969627845148161055e07444a44141856e0a6c1ef8299118e00f447d83a508ba050405980a506fe1c6a0a0c2e708ba231c1d283c911f219cc094c3570d7500160328005035a03741f6829f064206b40948141143a060402e83fd0c0a15cc2ad80a70fe905061f6829f064206b4094818100ba2fac2ed8a8307fa05ca094c18100ba23c40a08357073213a40948370835b0fb414f832105a60de406f805d035a02a41d28c1b0b1207042c5437985a60a7c5ef83c906f228741ba8399082b02a4059868486f30a7c190833106f10ff61ab839909d20dc21bcc2e1052605cc05981ad01520d5c1cc84170e350b4e14f8bdf064223c4463829305c20cc416983d918310b4e46383a5079223e43d58357082d0016032800505a603742218173014e0c941cc80db00ba13a40ed823706f10b5e012831c85a723c4096814181ba23e2096ca9502532fb4300400580ca0b4c21f83fd05a6007c0b080b3035a02a4226804f0ab215742c98a89000a0a7c1908b49074a306c2bd805d01b22602002c3df080a105420c8141000a1bac37786ed025204b431d845d05ad11360d6829906422d242bd8a9c8887276c24789e087fb0b4c1e48173016606b41cc83fc887f0f044ed42d385a6231c1d288f106620b841ca8c1885a7231c1d283c9118e02cc169442f885e26fa216c2e7085910ee24e85e4885f0d5c1738a410c52294c21680af133110b622e8161003e004c35d4427807a0a621f4c16115310d861e483a505a7029434241e381fa0d3c34941ad918e0f041ba4173943a0f0447c4065882201920b3ca1b010901961fc82c505320c8414d83df16720154032830702ce109c1ba416785d20d5c1ea800b001a0fa2032c16700aa0b1414c845d05360f7c59c817305d2078c4ed8375004203ac0c481ad0ad601920f1cb390db610ba081c1030c9d05ce1f583e7129a245c3ff8801128225240b9894b074a0d8413f82e106520e5416985a5121613b427f81e2884f0ba41ab8293005a0f544cc812b07d3062427043079246109c010849d0c11059e162829917be0c1c1e483e900aa059a0b9c3311281059e1cc867306ae0a6c1ef842d05d22cf202ac2c505362ce40178a9300aa059c0b98137011510be0ba899887d30f241f4442d86ae0a6c1ef894105260b8459e4427815e245a20bc42d0f51046616284170cae2f8c3db81190561105e20b85ca87d326f450e83a518b1052616f802502910246059871a806b00d415c8aaf01220fa20eac2b703aa0a6c14c8b97083b0f9c05d83a687f3036c3f742af85ea0adc01d82af07f22d2c15644118b9621c45f143fb856e30b21f7c46707c30f241d086d0810f021c1e9cb2706ed0eb622e81ce86c729043118a5500510a4627a829106c5011600f80448757062c1a2425d80462372022c1db06ba09741118a9f0b0601142bf4345868a00a20b7c16102dd0d1631b8442811f023c1a283ab0a52146c3df43ab868a023c3c685130f1108fe3be823f0ed50cf619e82d4827b0b1409e43a78982122a1cec12300b105160a2802686f7017412b8a0a86eb009c4da43518e2e08d21a6c6cd069a1a745dc434d8f3e1e74285879a821304241d3834c869f08243fe8916821304242f089c0869b0eac1ce89bc868f0ea42824225844a006a18ac41d17310b2616483150f72149c3c243158a46148428e878281971b1404480cb0d8108d618a85d5046a08e43524345811e1c4c3d985150f0104261d48108867b136c116415b82b616b2022c5990ae601120fbc1f700d50c9e052835085b3055c159429d876202940b44277823e08a44b6425787360d5c51287ac845301dc114424387b225ba0adc5f31506056a11fc2390f4108a633b8344841303ac1bd41fd8db626920e5c617084d05be0c48bca80f707f40f7803300f605520aec05d077230844d2415b873630da0a1c077010d03ce23780f2827b11bc0d4814b02e212ec12b40f3833206ec07940d180ee08a205fcc4f17e9023617b82990536018619583e704fd008e03080d70045018615080d101a6008e05f817d00460234030813d017e037403f82a1004e24140a1897308b608fc59c88b28287205c09ac2f707de04d41f6827f053d04f601682a1004603740138b79017e05f4030808d11662ce405f4061899e0182085c0dd004d01861508061004d023601182d9054201840138467060217ec2c7823f02160a84013808d01be2ce40ce88b48217119c1508061004e0b641a3830081832a1460d40bf85420234030c0dd00470a84068813d00c202fc011896702fa25c2011c023167204f4011806100ee02fc4e58c570452249205fc061004604f405f8b3912cd02fe16c84670602042c2f840618046036c09e813900c209dc4bd40618042008c06d813d05b20a4c03b809f017e315c060893b005a0182060c13904ed02fe09c8277023d027e09c8049835217fa011c13d05b20a4c0ad81a901b605f4011805f182a259a011c13d05b2)) (q (ReplayFast.packedGroup 6 0x88406e80b3083e23b446c81db077602941bf86f680eb037446588bf056e116c0ab829b113a0f7c519405f807e017c47e88c900d30eec0cf405f91fa034c06d8095117623ac454819102f2188c15b8254802f012c00b805f029601a404080dd02fe052c03a817d0442039a03ac46f05ee06640dd808d00ea0a7c202813081cf008c0738920810307f417d80f3004e0e840ca4069845a007401181c101a603144c1405f844a005e0258069010205fc0be801701ba035c011822101ce258c02f89df04460bf40bd800b07fd039e01380a305f602cc33d81db01cd08860f2832b06a5005e0bf817d045e009c0118a2313ba116c17e8229002e038c1d48221150109565a384c4845f05f411789e70bba2772117c0d302fe08a60118a231416260c17e85e881030a24034c04b00d208a406e8027004605fc1168945126e0b741dd80a900062e342f985fb003a196c2b8858f010108b606e88cd004d08a60fe8023034a288a08bc255010901a6025806881030204116811681db0824576406980d205fc06e82b714ee061c0f280b301da08bc00e8ba50452249a117c0dd08b60bec1dd80a90df103b60bf80dd0502243c522891280d3052c15b8a7705360f7c03483a911d203b2116c239186108a600f80a9174a1bcc0ed893c81db253c38889e680d30adc53b80ed01a601a2076c919138603b44cd4069856e0a6c1f583e7053229dc06d80691276069450b4225829600fa10ccb2d0c4507065d280268097012c03e81c100460cec46e41c1809601f44718023038223720e8c1d10431000e001800916f507061cd819f95d623a20c7c46b01f5051617d845708c603ea025c14b00fa063c0a2802302fe0f943ec819f07c60d6c025845708b6118c47a8a7311ed067e0bf83e501a608a445b4145804622940a288b7033e239c06d8879004d051645282df01a6035447384e9064a05120c7c07d0512052c0c7803f11560b7c15b82990642070446583b506b623b406a88bd06b203942128c068383036c47680d3088e22f20c7c3570736116c16e818f038108862fd858f147904de11684d9067901a60f280bb074e095c19684f5045e0c1418d8235026e09ec1418224802f049c6238185044201a4037801705a10ace06980db05fe258a144c2b702af17ac01d817d0532055c15c8652832b0f2420a40958faa0654587865305ea00ec0be83db003602540498b970566101414f4233846616820acc3071309051e1498158807f0bcc15b828908de0adc01f8146860f111c50642ff888e274211bc23718d10b361ac85e90a9e0b342f240ed804a03b210ccb7f16f61bec2f94065805e0864032805280f707fc03d4197944e0d740cb42d387360d5c0e042b98126006a0e9c4e903a62af213bc9511275090e1ef82db098507f6011894283c701dc33b8376832f088c56141778046288a0adc077069503ee07d800502b605dc0fe82af03c6065a0fec1fd055e0c1c46f41fd934a24e406b824313e905de0ad80fb000a05dc0cb82af00460b6c4fb805511ba2dfc2f985fb1506163c5a18aad023e06b606a896c832f0abc013417782b603ec00289a513fa0e7c1e48055134a105446f415b81f600140ad819702ee244406b84cf120905de0cb81ad01d607f406b80fd02ed07f620881e38046133c06b896c835b0e8416d82ff01ae17c4385804c832f269449783a503fa27d420888df0152035c165896e82b703ec002815b00460d1c0cb89a712620f240d688cd11c106b64fb82b9035a116c3cc419781f600140ad8197068e0f2415b86c6832f0d5c011892d004e1eec26b415b81f600144d289fd125e0e7c0ad805d079203540f1415b86ae2d0c3dd860081f7001407d815b032e09dc06e81d485030b6c1404227844e24c213bc27701ba0b6c498828187420b4a13bc19708220374470419785b6037406980db13ee25c408f82931829056e00280c901f609dc1b581d5069e0e6c1ab82db020a0adc5a5829b05320f7c190803d02b613a408f8281034623a4499886510d227345bf812b003e17c42a586d3172619bc0cb8670869f10441cd83570676238c22d86630cf90cee15b842684ef03ec01180d301b609da169c67905fd03ee16980fb11bd0c1e1e089f481f703744fe80d3152a25bc07d860485a703744fe80db01a6104408f896f13ea0a4c1708c08855b196447141ad95be280a0bbc0a50c2505ce052867482b30b842bb41338c86188c0058176822700cc1c3411181fe250a04dc03b05ea2e040ac8c230265001600281ad02e6026c06f811101ba009c2338a810bf6163c01183a90c42306c49b411181ba009c2338a810bf6163c01183a901ae0444368837f053e0f7c4748a0d0226261204dc00501360fba0f0cc1b1415026e0d680050bfe119c1f0809b03c1095e241848c83c3119c16d86630d9e0e845c486d10be6047434a838b0bcd05ce0028467035a095c06e802707522a0401185fb0b1e05cc60d80df11cd05ce01383a905b605cc14f832101be078212bc1ad000a119c12b82d3004e008c15688f30f0e2772156c02708ce0ea41e482ac85a700140d682570bfd0ab6339843c84af0fb414f83210046060412b81e111e5095e233825684cf188445241d1800e10f20e0c78f053d06b600282db056e0a6c1ef83a1098505ce1ef84c2828f151c133413f965e04fa0a0c1db13c1) (ReplayFast.packedGroup 6 0xb7c0208145060617cc32d80b7000500d6001804107f2009c01a803c80970c941934041812a012c0018041007a0b140b8846f0b9621f45248059142a12ec1b280310116087c5178423038e112c22482d481330c940ed80a5046d0256001813d0079012e0018041007a0b140b8846f0976172c1f5829907ce04f443e8a4900b200c4045827f03da087c10d84230896012a01ec09501be00f204ac0031672026400183f9058a0a641908055012a030448d8933124e24f41dd8c1b03b602fa060c0030b960b1414c809906420f7c04a80e701860b7c07f80c081870b7c00180990b960f7c061811e81ff02940da40e785be000c04c83f90b960f7c04a89a90187119c03f40c180060fe44ce89cd13ae0eec0608b88817f02940b340b784d6172a04cc17f0006315c04a803d0132008c20880d7004e2514506898505be002204cc0dd007901d603b8074812b005c01e810b0842000a02fc3d115b900f601e800318ae0fe402a403d802e00f40bb8017007a07f400b803d012a008c001805f07f1025601e8095002e009c0118a0b013227dc1368023013227dc0c684610f450266011805f82fa017c4ee4095807a005c0fe8177002e00f4011817f13ee000c1268212807b005c01e8027004602544a282df01a6036c0ac409585ba008c00b803d004e000c1fc80d301b605f415982fd15ba311c4848223126d023627481db06b2008403b8325010d00f601e83b5002e008c04689f90c422512046c3b5065e000a01ec03d076a005c001802302fe283403ec2c506b500f600b845b02fe0b741da8023060617cc541865b007a040449b403d85ba0ed418185f1146e000c16e8a6d10f9005e2088003807a0e840018023002e099c011800300fa23cc046801705b61f643eb84c307be07cc14f407d802e119c3d6807d0be502360018023012a23cc08583bb011902560118003163202341f180db01a6239c22388b6811b008c00188f51632005c5c485f30bf2196c2cf85bf012900f6046803d00060b6c00b846713da17cc2fc865b0b3e16fc04c833b115502661508095802e119c014812e80ff0624099843080fb196c16d801708ce10c41ef82d2807b03fc00b400380fa000c01e82db002e008c23381a905f60c042f9865b00fe037c07380ff0866139407d846b128d01fe001803d05b6005c233807f060217cc32d802302222af40c080e680ff000c01e82db002e119c18085f50ab60fa40118281124101f6001803d05b6005c011846700fa04e418085f30bf2196c2cf85bf01fe04bc4a2407d800600f416d80170046119c0ca83010be217d451b855b07ba0fa4490403d969600f42018016807b0adc14c803d00060adc5a5829b07be02fc0cf816e800704ec00b802308ce0bec32c807f07da0a7c190807d01ba037c1ba80b7060217cc0018571155501f603f83ed053e0c8409d8659002e008c23382fb0132030c2fd807d01a6036c05b837b0262260c1ae82230b0101f617d8017004604ec32c83750132030c2fd858f00fe01f40c081e080ff04ec32c8017035217fc17b8149030e01fc00b802305f60dd42338a8107762bfc05485f302c2057c32d884d05b6130c21983df093e0a7c04a81c504fe02cc1fb87188293008c17d8375002e008c2338aff02c2277416d81d08277052401182fb055e037409d837482930abc16d801708ce052418085fb0b1e17e42df85f30b3e196c09c8023034a009c06d812f02ad069600b802302720b6c233812f0046055c55680d5130905261578017035205242ff802682df005c23389e702de253a0cfc01708ce067c00f816111c9067e00b8389124d067605d832d08560c6416a4195802e008c233894513be05be01282df02dd055e00b846714462af4506413b8276052600b802308ce2a0457f85f30bf2058432d859f0b7e277c16e812e8277005c01184670272037c05b83010be617e42fd865b0b3e16fc2c7813b025f10c4219849f149604bc220413b80460674506412f825e0252088c01700460442098c01708ce14ac5c440e7802e03fc49b40c38a4a005a04cc01703520bec1c2818f14c1025611d83f4811b00ec2e7801703520fea00dcb3b003502060c58c27068a0e3410b4069975622ea025c46f1595002611180e506d215945b1800b0012030a01fc03b05ea194c0fb809905b22bba00bc017007e097401f801700960ab4040404b802e00fc12e8017009600fc47080dd00d22302040c017007e008c46e8b4b007e005c01188dd0676005c01f88e3119e228402fc2fd15b900fe00b814b007e017c0408659004621741aa4081802e017c025803f004619644fb405f807e005c02f80dd0046020404689f9004e0b74051801d07da0a7c5c68003064224fc2f9408d9696020601180dd08da27e401189c7004e02a416e8bf5000617cc2fa865b0ae2156c027813b0701017e00b804b004627dc5a58a03004627dc15b829b0bfe0f7c20f89a6807f005c040803f011a008c02f408d828a052201fc023007e0234496403f804600fc046cb4b181d020600b804b0102008c19d89f68103005c025822680bf0cec496403f834a27e200bc017009600fc02f802301ba02cc0be80dd004e05fc47382210102234a03ac12b15ba0084580405f804623ca01fc14b007e052c025801700be05f403a408183b613aa03ac2b705360f7c14c807502fe))) (q (q (ReplayFast.packedGroup 6 0x17c0428099015a0a4c47340ad85d62dba042c8d30612234202fc8c300be22fa03ec00d010901a602c800d00fa044409d80a507620c94056806900b902b609d80d502d2067a03ec00d02fe017403a83b100f901d60bf805d037a042a02cc00d00b6014402c8075010a235c052817f11d6017c3818068810b10e4013c027015901d6080814502fe06f402e400d80b60414028836b001a01d4160816d05320f7c1f58321065a0c5c09283c505d62dbc320829300221814089857302b501d6006805b020a0144288812313b20f0c1ef83210c82182452c8c3f14820322006c1e900b604140288075001a060402e8bcd06ae0e64042400d80b6041402882d70019020622b84650009003602d810500a20bac088845d063a0034040408588ba0bac0e9829706420a4c14c82b702ed01d604281e900b6041402882eb0322123c0af8b4b010a016c082805105d607a40c8802500e902160f4805b020a014417581a9032205f406d808483d3016c082805106d610e420882f9058a172c14c83eb07ce06720e6c61b09d2173203ac0750261021602e805b020a014406981cd004a0bac274843507be0a6c14f82b70642111c0e0825d04ce065405381db052601e603c8084839b188c3138a550ae62b7406781c0832304cc0b8c0d301b605f40cf805d059a0442032c24500c9056e00e8b68824b0aec092404b8762012a002c1a90009054e52a81cc8287047413a408389d20ddc30086050a9615cc0088082828311dc1e54013872620ac3074007800e004a089c8f7028210da066c20705860f0c61981e9081211ec0b880cd022505061438214812f31440cf406381be0b1c10381050b960f0c441809680b301440198009820a002402bc0b305820a640b6830d05a5002617584390012035c06f805d00c6063413681a300b2015a031c133151e0622004c0d702fe017417581410322049c2a7856b0012018c012819e80b308c408280e50d160b3c34f4033820a10e416285cb0532016410380331106037c04bcbdf062611dc20783b917a60d0a02cc03100b2172c1ef807f88ba0bac03f405988aa04c2018c2c5053204140b8817f10fa292406b809707060164018805c80af067c012805681172c840cf80a5074a0b2a018c031011628bc0f68350828307045478110813b0f7c0b6407585d6054a034c1db04662b7202bc06306de159a028c0190412014448c8057134e2fc44cd82491192081c4db8293005a11fc06a80750099015e0be899b02da0f7c0bf805f1361014600c820900d22fc40288931124a200c160816d0532036c1f38af901760a2c49d845d074e076c092894306621db43b7847704ed01465f8816d01b6034c57c815b058205b414c83eb065a0c5c092832101a6036c028809d00ad04961768bf908020aaa04ec24913ee047c0ed872c80af008447588bb03b601dc0a1405185820a640b683eb065a0c5c24c80db01760a2c12b80d30872144435980570a0607b4263803100420274028841304f2049428680c900ce117411f409d86420e7402c809d145e0d340a0899082b7272c0ad896680d300640348208824711ec1638171073a0c4a034c47b02fa2b8421c82c101b60a640698c33062602ec5ef8123023a140c0f48069014e1c14370838f0e1901a646b806911d5082605f81d104120a0c0be8101056e036c14d82d100b908260e880bf04120a0e10d83f9179a0512104c167005a0a4c06d817d01a6017408082850369006606e8019061a0a0c10482b8842f0584085420981862ce408580d70412085a168c3df00bd0a0e57080c3056e18ac09d80250276029c059866505650066168801905060b0406f8913122a0cc45f882990442243c5ef84fc80330a0c00c80b305820a6414d82d391062f7c189840f04f1006614182c101ae013406f843917e20a6414d888306420e0c1898477081e0064209828d00b2027404581ed0a0e0d344cf802102810b4614182bd88f60b0444183128507030c1ba82bd03e60a0c06142bd852600b415942b983e6030c5e6813a856705fc02e80d702fa0134142810a815b0b04019c17108f621f402c8033006202b2156c1cf01810a0e25a8a3e828301dc0a08b0c8287050c0a0cafd0b79000e001814082bb000c0ae428180062a5a13fc00307e507e600181f884f7000c55c426b800629ea133c00310450976001881e84ab000c3ed424d80061f7202ec00300b9090e00188868477000c4df4237800620e2117c003107908b600188928453000c41f4227800611a210fc00313fd086e00189fc8427000c51541fd800623ea0fbc003145107ce00189a483c3000c4e041d1800626f20e2c0031215070e001898a8383000c4b241b5800626220d2c0031319067e00188b8832b000c4c04189800625ba0c3c003143d05de00188f082df000c4ed4167800628720afc00313e9055e00188888293000c5104145800623e209dc003118d04ce00188de8263000c4e4412f80062792088c00311a9042e00189988203000c4f040ff8006278a073c0031295030e00189168183000c49140bf8006252204ac0031281021e00188a68083000c4a6403d800624ba01ac02505d62ebc1c8402795ee070c15e402380060fe44d2401783b60d6403b80868007005c011800300820fe401383bb0486172a011c00300820fe401a802300aa24b201ac0350776) (ReplayFast.packedGroup 6 0x117404b81cf0302040204bc1f7043611740a2801d03a202a402e826d031617240e785b302022db4019408380ee0a52030c00f00aa0184059836080c301840ec823b02760d64067856f0f2207541ba406180aa018402e81f3076206c43028573064a180410f813302b600460088b2a80c3017407780610c520c9452983fc80c3186c11d400f81b6003a016c35905260b8c613400f87f201742ff800f03ee086c0a280d3036a01dc0c581790059003e02e800f043e034c0e1809b018e111a007c05d07f2003c00280d3014e0c9400e818901360d640af82e30105003e02e84e90c3618a4529800f01a60c9404b400f80ba186c31385730c46295400740338ae2167c356400f864a292c007815a8063067c14085810c5a10d2012c3b70065002602e8485051a0164361400180620024000802501a6036c05b40258e760ccc1f58b3102490026012800900c2000406280d30385018600080d301b60024012806101ba02de05b802500120ba40e58158816f00940048a2301a2263a030c0dd08221fa40fe873b02260492012ca7d0049016e1ac832507a6033a02bc17d0435005e1928016804b016c02b802500c20cec05b406186760182076c45708ca03ea012c05700b6060402e8031004a2d2c5b580e506422f7c1e38a61090a01645bb87af0c0a0cc41fe816681cb14240c740b7960601d61e0816e80c30f040af405b80ae00040d480d3044a03141e0819480b31394274821280af0004006833b02ee00c40a2800105d205c420d800480630374000402d8ade2dac190815a8047122461d400d827a0fe2002c3f9026500060048001001a001411d82c117e2267401188cb003e0a6c1ef802d135205840958b5b0b86293a016c23b05820a6419089c315c207d44dc402380020024006823b040e26e4002802717e2270c4ce80230305003653e800c804703541b3804c801b000419d8375001a2ce4085802302ea07ca011cb3900e90036000813b004a001409d81d1064a0e442ac8a830c8100160008005001208ec06b830d009a03444dc4005800a029c00e82e901ae03b2002c001000a0bbc00682c102da1f1c3e480610531001619d800102760dd459c8293005a042c1598175004500060008031000a015c02c826d00fe002407288fc80b300c402c81a90fdd000602b8059001200140008a1680af02dc02d805681d7029433f405b8062001405b805901ae191c081826d0352016c07e80eb0d1e0c540b94103801225f40688a0c81cb02a41d280eb08ea2c4408a405981be0354052805b01fa03ac3098005074a029405b864700b200240008a22816f0014018800901ca07dc05b80ef80fe0172072c009000a00c406f80e500b901fe1d880a5064a01fa072c0d70386039413680a5021e25d42c440b7801200140fb80d5053a070a006c2ef0b4e0032002c005016e02cc0528a7d079203ba05bc005001a2b7c00086db02cd001653e80b7016600c4052800508d60f3c077c3a50d09001600284650d0d02de3588adf01ae02941d286db0596065203fc26d183d00ce13984e30aa900c6019803100fe002405b8b2111c502de004821f01ae25cc32383d913f101fe01880b7006603bc06f805b01fa02cc052807f01d6040c1df83b9051a1b7a081c3a501d61b8a077c0d7006502de01980b705de169a05bc03115be0462056c0a500ee2bca045c0ff00ba168c0e14031806602b4045817d0061022e056803301ae022a056c2bd0067002401980010436280c358803300022c84470407f964204ca006c2c305de28e4006898680d3134c14840338066000401a817d02fe01740de810080c72ffc1d8809902dd01665898b34806b2f740134033806629f40048035164223f201ac009076205f40bf8b2111b20264476403380660894590814504ca05da019c00903fa07dc1d880a9001200cc2c681c280670354056400d88e20f2a004c00900b601440198b39001a01640048033006a191c0c180d5009a018c0c683590872016c0d182eb13b20f7c07e86bb01de19a2031c3b3134500d601980590012003459c81f308ba042c0148a550c4602da019c00d001200d402c88c1031a04ec3e3836b05d600cc462829302da0f7c09440338e760bb415a811307be0aac52083f10c46183452f4001864a02944e9800103210026019816d07be01fc00483c313b200343238059021a2fc403183e701760e9c03489f700b2272c052800d05d6016c1d280eb06620e544b880d5023e2be40ed872502061bd2034c059001a002432389d907be0f0c1908bf1014a0ec403482eb054501a617589c7022e01a40d64009814a00d402c82eb00b62fc4160816d0012233c14c83df11c20c841d8811700d2035445941198db6057a019c131028610e40c68059001a016c59c82c50b9600cc14c84ad07ce0f24196831702320be40ce4119858a020408c82b104f210040b48005077a1d7a0a1c00d00b602cc05283a501d61a140a18674826300d402c813316720b14098829900420c840c8c0a50f8105a660681a703f6187a08bc11f09d2076c08b843482470ec405980a500f9044e15a8333083a0a6a056c05d07621da40d8408595f20794258829e80b300d402c407d8d0e1a04185868480d3039432e8c0680b305f402c405f94d606c202cc05900d201f4006817f05822b8423d816d05320c4c1ef8321072e)) (q (ReplayFast.packedGroup 6 0x19c23e8bf9091e030a016c027005a00d203dc10506d601e40a88144806b001c013803500f611740038105004e004c091407b86d6041403c8bf1020501e606a8a14806b009c5f880f109d20d5c0364007800e034c01a8bf1011100d6009800701a603b401a817f075a039a01ac00701a6009c01680c0800f004c0138007006a0dac03e807b01b60d6408f80fb00da138c033847d17f201e4061407d942a039a03dc02709d20d64036c2c102da01b414c83df08ae0c8462580ac806b0454026817d01b6043408c802d89d2027412f4007804e2fc4016845d006a001c30d86270b2a15cc009807b022605841b6400788ba004c07d816102da0f7c003811080f70234013406d85820c4201ac10d01e20d6416081ea805b2fc422e801301b603b4044816d02c2007c1ef88e4804f00b4009802717e203ba013c051004e2fc40168103058202a422e8105002602cc03e8709077a11dc043402d804e004c0288105005a00d4092816d08ba0f7c059807b00da033c06f80fa80f702941df8477074a1c6a01ac3ad05820a64190857b01ae0452016c027003604a400f816d08ba05841ef8bf6804f05fc15e801300a20414059817d010a006c03d81070152076c16086f2802710e40068027005a0034161829b07be0a641908043006a004c08f84e9086a18a45298be8806b2ce401a800d05860a6c1ef8299064229043148a5302a900b600682070086060406a80db01be05fc01a801b016a039c026802d011100d6082800d040e010c1618299053600d400d837f0652037c15e8313066e004c23b840f17a60d041a14035801a0b0c01a829905360f7c1908156806b041400680350586040c1d8835b023e0354029811482af29043148a53015d05563208050822303040698a4104320462056cac906e1019605780e680ab037c00040338066041402a800c806700cc02e80df005100ce056803d00ca04441268255005204d403280ad022205f4056806502222dac056813303fa09b419080a5006616cc2e440338316167c0eb8032815b2ce4056415388be055a056c00d18ae08c40c14065846204e40328029001a315c0c14065820a02b40068b3718ae035c1c18065046204e459b8373001a08d41158bd70bbd02b609580d7033e0a040564151873e026200bcabd06b224d2000c001002d051e00085aa828b00040d541438002054a09ec001115504c6000819282530004498412580022282090c00112890476000893c8233000448341178002243208ac0011209044e000889a821f00040e2410d8002240a083c0011275040e000891c81fb000445440fb8002228a078c001123d03be000889e81db000444e40e780022442068c00112650336000891a819700044a740c98002039a061c001126d03060008912817f000406140b58002245204ac0010181024e0008926811300044874087800224a203dc001124901b600088ac80d7000405f40638002025201ec001010d0096000803c801b000401280bf001a035c0e240418ad221ca006c001001a0fe406183a500820f5c04a40418002003401e80ed07f2030c07480bd01fa0afc5a387290e4e104c30a402580020dac00b800d07f2030c01e80a5064a0094072804080a70ec40528021064a2ca2018c001006100ee000836b006310e400b400d858a00040be80c102fe017400681db006202fc06b8107038900c6274827d0535003600080c301ba00040068016805f070c00a8194805305140008357010e00a402e80db0302035409d803f04f605dc2c2829305c2098a014c35709d200a45a1837702760c84069829f07be00c2014c6090c0229645f681770002021c144813301da2af2009c01b184a004c22b8313077e116406440138002004c06483bf0a2211dc09089108027081c00083a309f60b9c496833101ae24141ae80128037000400d8029005e24c4612821a805f00a421c800118ae02fc013c0cd004d00a6000801b11c222a428c8144803700040d484390036018c014802f035210e41788bb100da26bc0d0802f05e201b45d881ff03de05540a88053016a03c403d8491092a0c7c61a4029800202fc0d484390346062c1a4401b88ba00040a288a905e206a421c8029058205b42d98b7d061e103c00d82e508ee00ec47f818500de04743cb8bd3019500a60148144807700040dc88a9007623cc171814500d62fc41d588d680d70004454814505e20b040b6830f081e11dc125808911fd006e00088a9028a0bc403584a117e20b0414c816d0126006a014c59f00522fc446b40cf88b205aa063c4b709720a9c121401780c605fc031800f017e017400b817d037a030200bc05d09d2021c00e801701860ec404c817d0181005e069817d038a005c0604063801e02fc073803d064a018c06183b1018e015c06a805c818f003c05f806301860c9404181c480c700f407383f9010e1174031832506ae0732031c05d03020ab202bcc69050e186a007c00f0352315c03181f7028a0a240b38293002a00ac0698057036a0404062c285016f036c02e407986ba051a031c00f051201e4069806102fa0354031805c80f3003c05b800f0512315c03080db02fa017427480c5033e070c12e8267032a07040538325052600ac0ed8078818b0d6419281e2816f041450a409787622ca2030c23b002a0dd2007c00f00c2015410d81f7028a) (q (ReplayFast.packedGroup 6 0x392002c003000900260018008806f0abc006403580060572018c003181d00be0018bd280571114006402785ee0032011c0030435006600181f2802f000c0c440158006060a008c00d05822df41788a7d02da0fac1f3829911060672007c5ff00070064007817d00060054006802301be017400b810b0382009c0088034804f003401181c1044611cc537812f01c61394138803a802f11bc06f802f00b900560118a14800705f406e800f08ae008c00181c10202005c05b4003801e000c06e800d08ae008c06d81bf00ba1f540b380170329000e06e8031001a003c62b800702fa115c00a802701b6037402e8085002e000a013c023038611cc0d24015801a0b840078c57000e00ac149845700460054013860101ba03141d781b4804f00340958c57000e06a452a85d9024e05ec12981dd029e09442d78130802b10c43118645001a0b8462b800700560a4c150801f0352188c31385d90b2a031c0ee82a516b6053c19a81630285003e00680150352052c06e80f3001d000e08080030cc2011200ac023007a05f40068023004e01840bf805d0116005401b4035801a03fc00a816e804f003401381a90296008c01a403786ea06542d1816e806b06645378acd033600d401b8201099a09a40e3844f080e103414d403d82fa00fc006402f807a0034017806118ae001c095822302f616842b9837c805f0034011802e807b0a24006403b847a171c51a8a5502f6311409581c0806b07c45914029826a0032011c0d301ae00340118035035200640a5803b05ee066423781bb033600a412d817f048e084402e800d05ee04241e680670ae900ee0068019001d008e0068019006a04241e681a90296315c000843905ee066423781bb0052008c07a803d00820aa401d4041801a00d400c8001033211bc011803d18ae0f3408481a9029606ec17b802901ea010421c80070152028411b822f03a2078427187630f0a051c0a6814f0eaa102c3d8403b8e361bc438086f700761c7a01ec00d05ee01ac268803c8077093c11c8523007501060038203015602e438082050ded008e00681a90032052c000846f033206ec17b8029006a04241e68c57000e008c0f080a90092010410180b900f10126006846f18ae0242011c2c9011e008c1af84d106722e5427784ab067d010600680190002066421c803502120f3462b80070352084c0f0822706ae02a431c85a9008207e4273832306e218042ec8beb177e0522020c00d18ae06a438e87830ec2295c1278753029a04c201ec42908a500ee11386390c7e16a42a9813103ce06ba01cc3a50732074201ac00d035200640a580d7000211cc0cc81bb05ee00a45668a6f006a03e40b24035801a00e42e04029801a07c40fd80f700e1009e0068153002a077c11640198a320032008c6530faa038c0c2821c801b00640068029004d00360148357001a00ec1e1820706420044090829305c225e43204027801a009c0654019803200a653e800c8033004400c800d00520334103812105c20cc41d2839501ae045a00cc035020a006201ac10500690036006801101910036006833b0782018a01dc0110053001c01480cb003a0c94053803b023a036c06a80cd012e045a01dc4e900b6045c06980cd07620264049817d00fe0342014c029006b0374066402981922fc408280b3000e029c0498029023a021405840298082036408b4013826e03e4130806e800f001c02580290a32012c02b8013005200f41ab803500760724274806c806b00f402b804b0026001c014839f006a22cc06a804905820d6a01ac04b00ae004c01e839f11c60b9c01480bd01d22b5430080af06420ccc01a4057809629f4014404b800e037401d807d006501261f2811e800f003453e8006807b00f402480dd005101265f88049007b022401d8033016600f407e82f1014a012c09f808711e5012e07e81a9051d00f6032832500760ec4019803d03522a5430285fd011a001c04d80570662012a02bc8e700ae23d201ec03d00cb022401d807b0302235c19280d501060192046c03b14fa00ca044c03b006606a4059808905de06cc201818117a60d040754089807600cc003807d858201f203dc1a90272303c03d408786621a0a03ec0dd110600ec5be803280f700a4160807b00262934014407b813e00ec03d80d500a6019203dc139007b06a40c1400d801a00f203cc0790f06083c38040798416083438e406b894a13ba033c259048204da003c0070279019603281130a3200ca032c065116622d41368033022602941d282f1020a02cc070830d027e22dc19887150dfe0efc1464065822604140c080df007e22ec09688b6808303a40204035806a22cc30888dc80a302ec2db403b80a200ec09d80ed16fa0bc40a0830e80a304ec076803b11062df201dc2c10275005e1118016806b0b8417389f8805b010c0594025842e07ca00dc1f3026621b40af4013803623f2008c0070026009422e8011012a060402e802d00d609fc0288bf301ae043a009c007002205f404a4011800e00440128013005a01ac01e80dd017e028c0bf805d03b604e411080b30cf500b6003803a802311740098007039e00f2003c2c1168e00d41b18013005a04940038027020a0b0414c832100ca180430280110ae62aaa016c007020a009c1b58079005a004c0138007006a01ec1ab806d09c6) (ReplayFast.packedGroup 4 0x220024000800f006200540e880d5009a0d64001803706e9000e085802100ee04ac149800507be0a6c0038003105d00161498021000a0b8421d400180120044002800b0002037406f823b00ba065c06b804c80170024008800b01ba08a440280288017004400980090016074401c805f0031002e013801101b6034c006805d00d2002c009800514c201641e387770f6a09ac1378b6b0f0a014408d802a8017004401d40098022002401d8011006602a400b80110066002c5a5801c801700cc002845d00162afc2af8a650ca200660c0805c801700140058a4b14aa16c4328805500b9005e0088033002e006400f8005075a006c2ac859316b60f7c14d82b7003b0f040c3401b809e00ca00cc033000a03fc22e818b003a06dc2d985b50b3e156c0238a4a802f00cc0028161006e01d2004c011020a005c004818101aa005c002801904e6084c097805303490066082802f0066041401685ee802f0414017803301be017401680a9000a09b433f4007858a001a004c03500110036006851680270204002c0110026006400280dd0045001600880130032001400d8073002d006e008801301a60062009c037002200cc00e8043020a006a006c0130019000e00180248037000c00d403b8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19894 : (runProg 6 (evenMask 217) (s19894,get4 s19894 0) p19894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h36 h38 h44 h47 h54 h70 h72 h74 h85 h98 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u101 (R u98 (R u70 Z1938 70) 98) 101)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u78 := (R (R (R u70 (R (R Z295 u66 66) u69 69) 70) u72 72) u102 102)
  have u86 := (R (R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72) u102 102)
  have u14 := (R u78 Z671 78)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s19894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6140,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z1393 91),Z7666,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u116 Z2674 116),Z3742⟩,⟨⟨(R (R u10 Z480 10) u14 14),Z6531,(R (R u10 Z480 10) u14 14),(R (R u10 Z480 10) u14 14)⟩,Z1648,(R u57 Z2929 57),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z774 u111 111),Z7053,(R Z774 u111 111),(R Z774 u111 111)⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3246,Z5005⟩,⟨⟨(R u86 (R u70 Z1138 70) 86),Z7362,(R u86 (R u70 Z1138 70) 86),(R u86 (R u70 Z1138 70) 86)⟩,(R u78 Z2371 78),Z3446,Z5734⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z6262,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1447,Z7775,Z1447,Z1447⟩,(R u116 Z2695 116),Z3792⟩,⟨⟨(R u44 Z574 44),Z6736,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1765,(R u57 Z2952 57),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨(R u78 Z815 78),Z7086,(R u78 Z815 78),(R u78 Z815 78)⟩,Z2117,Z3278,Z5206⟩,⟨⟨(R Z1196 u85 85),Z7423,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u47 (R u44 Z2440 44) 47),Z3521,(R Z5784 u36 36)⟩⟩,⟨⟨⟨Z139,Z6326,Z139,Z139⟩,(R u78 Z1529 78),(R Z2829 u53 53),Z3835⟩,⟨⟨Z637,Z6781,Z637,Z637⟩,(R u116 (R u98 Z1856 98) 116),(R u121 (R u91 Z3041 91) 121),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R Z906 u22 22),Z7137,(R Z906 u22 22),(R Z906 u22 22)⟩,(R u44 Z2227 44),Z3315,Z5360⟩,⟨⟨(R u86 Z1238 86),Z7467,(R u86 Z1238 86),(R u86 Z1238 86)⟩,Z2476,Z3575,Z5871⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z6470,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,(R u91 Z1590 91),Z2869,(R (R Z3999 u8 8) u72 72)⟩,⟨⟨(R u78 (R Z720 u74 74) 78),Z6823,(R u78 (R Z720 u74 74) 78),(R u78 (R Z720 u74 74) 78)⟩,(R u47 (R u37 Z1969 37) 47),(R u54 Z3166 54),(R Z4927 u36 36)⟩,⟨⟨Z1001,Z7309,Z1001,Z1001⟩,(R u101 Z2307 101),Z3359,Z5569⟩,⟨⟨Z1355,Z7540,Z1355,Z1355⟩,(R u54 Z2548 54),Z3649,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6233,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z1399 27),Z7697,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2680 116),Z3747⟩,⟨⟨(R (R u10 Z485 10) u14 14),Z6572,(R (R u10 Z485 10) u14 14),(R (R u10 Z485 10) u14 14)⟩,Z1652,(R u121 Z2933 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z784,Z7059,Z784,Z784⟩,Z2045,Z3264,(R Z5017 u36 36)⟩,⟨⟨(R u21 Z1151 21),Z7371,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u47 Z2392 47),Z3470,Z5747⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6290,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1483,Z7806,Z1483,Z1483⟩,(R u101 Z2740 101),Z3814⟩,⟨⟨(R u44 Z583 44),Z6742,(R u44 Z583 44),(R u44 Z583 44)⟩,Z1791,(R u121 Z2976 121),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩,⟨⟨(R u1 Z833 1),Z7094,(R u1 Z833 1),(R u1 Z833 1)⟩,(R u98 Z2148 98),Z3283,(R Z5273 u36 36)⟩,⟨⟨Z1201,Z7432,Z1201,Z1201⟩,(R u47 Z2444 47),Z3536,Z5817⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6360,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u86 (R u78 Z1543 78) 86),Z2845,Z3858⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z6787,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,(R u37 Z1878 37),(R u57 Z3111 57),(R (R (R Z4864 u8 8) u36 36) u72 72)⟩,⟨⟨(R u86 Z920 86),Z7146,(R u86 Z920 86),(R u86 Z920 86)⟩,(R u44 Z2235 44),Z3321,Z5366⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z7504,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R Z2483 u108 108) u111 111),Z3602,Z5972⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z6487,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,(R u91 Z1598 91),(R Z2884 u52 52),Z4199⟩,⟨⟨(R u47 Z728 47),Z6831,(R u47 Z728 47),(R u47 Z728 47)⟩,(R u47 (R u37 Z1973 37) 47),(R u54 Z3178 54),Z4943⟩,⟨⟨(R u116 Z1028 116),Z7318,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R Z2325 u111 111),Z3386,(R Z5609 u36 36)⟩,⟨⟨(R u27 Z1377 27),Z7556,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u116 Z2571 116),Z3665,Z6022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6238,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1421 91),Z7706,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 Z2685 116),Z3753⟩,⟨⟨(R u91 Z548 91),Z6622,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1658,(R u121 Z2940 121),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z7070,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,(R (R Z2061 u72 72) u102 102),Z3269,Z5022⟩,⟨⟨(R u21 Z1164 21),Z7387,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u47 Z2402 47),Z3488,Z5751⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6313,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1500,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z3820⟩,⟨⟨(R Z612 u74 74),Z6765,(R Z612 u74 74),(R Z612 u74 74)⟩,(R Z1815 u97 97),(R u121 Z2982 121),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z7112,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u47 (R u44 Z2175 44) 47),Z3299,Z5338⟩,⟨⟨Z1219,Z7438,Z1219,Z1219⟩,(R u44 Z2448 44),Z3545,Z5845⟩⟩,⟨⟨⟨Z175,Z6378,Z175,Z175⟩,(R u27 Z1559 27),Z2855,Z3862⟩,⟨⟨(R Z670 u69 69),Z6795,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 Z1895 101),(R u121 Z3132 121),(R (R Z4885 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z7162,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 (R Z2245 u36 36) 44),Z3327,(R Z5378 u36 36)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z7513,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2487 u108 108),Z3614,Z5985⟩⟩,⟨⟨⟨(R Z352 u69 69),Z6503,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1622,Z2893,(R Z4515 u36 36)⟩,⟨⟨Z752,Z6848,Z752,Z752⟩,(R u101 Z1988 101),(R Z3206 u118 118),Z4972⟩,⟨⟨(R u116 Z1034 116),Z7337,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R Z2350 u38 38),Z3413,Z5634⟩,⟨⟨(R u91 Z1381 91),Z7641,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2594,Z3689,Z6110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6250,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z1425 91),Z7722,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 Z2689 116),Z3776⟩,⟨⟨(R u91 Z557 91),Z6670,(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R u121 Z2944 121),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u78 Z804 78),Z7076,(R u78 Z804 78),(R u78 Z804 78)⟩,(R u121 Z2096 121),Z3273,Z5037⟩,⟨⟨Z1184,Z7403,Z1184,Z1184⟩,(R u47 (R u44 Z2436 44) 47),Z3495,(R Z5770 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6317,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1513,Z2806,Z3826⟩,⟨⟨(R Z616 u108 108),Z6771,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u98 Z1848 98),(R u57 (R u27 Z3015 27) 57),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨Z883,Z7120,Z883,Z883⟩,(R (R Z2219 u108 108) u111 111),Z3308,Z5349⟩,⟨⟨(R (R Z1225 u8 8) u22 22),Z7459,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,(R u44 Z2452 44),Z3564,Z5850⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z6450,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,(R u91 Z1580 91),(R u54 Z2861 54),Z3875⟩,⟨⟨(R u78 Z707 78),Z6804,(R u78 Z707 78),(R u78 Z707 78)⟩,(R u37 Z1959 37),(R u121 Z3149 121),(R (R Z4902 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z7298,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u37 Z2285 37),Z3352,Z5519⟩,⟨⟨Z1307,Z7521,Z1307,Z1307⟩,(R u121 Z2529 121),Z3642,Z5996⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),Z6512,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,Z1631,(R u116 Z2903 116),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z764,Z6857,Z764,Z764⟩,(R Z2009 u111 111),Z3211,Z4986⟩,⟨⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z7345,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,(R (R Z2355 u14 14) u38 38),Z3420,(R Z5709 u36 36)⟩,⟨⟨(R u91 Z1387 91),Z7658,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u116 Z2623 116),Z3694,Z6126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6146,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1394,Z7676,Z1394,Z1394⟩,(R u116 Z2675 116),Z3743⟩,⟨⟨(R (R u10 Z481 10) u14 14),Z6532,(R (R u10 Z481 10) u14 14),(R (R u10 Z481 10) u14 14)⟩,Z1649,(R u121 Z2930 121),(R (R Z4743 u8 8) u72 72)⟩,⟨⟨(R Z775 u111 111),Z7054,(R Z775 u111 111),(R Z775 u111 111)⟩,(R (R Z2035 u8 8) u38 38),(R Z3258 u111 111),Z5008⟩,⟨⟨(R (R u86 (R Z1143 u85 85) 86) u118 118),Z7364,(R (R u86 (R Z1143 u85 85) 86) u118 118),(R (R u86 (R Z1143 u85 85) 86) u118 118)⟩,(R u78 Z2374 78),Z3447,Z5735⟩⟩,⟨⟨⟨Z88,Z6263,Z88,Z88⟩,⟨(R u21 Z1455 21),Z7785,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u116 Z2698 116),Z3810⟩,⟨⟨(R u10 Z576 10),Z6737,(R u10 Z576 10),(R u10 Z576 10)⟩,(R Z1786 u36 36),(R u57 Z2953 57),(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R u78 Z816 78),Z7087,(R u78 Z816 78),(R u78 Z816 78)⟩,(R u44 Z2129 44),Z3279,Z5235⟩,⟨⟨(R Z1197 u85 85),Z7425,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u47 (R u44 Z2441 44) 47),Z3522,Z5789⟩⟩,⟨⟨⟨Z141,Z6328,Z141,Z141⟩,(R u78 Z1538 78),(R Z2830 u53 53),Z3839⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z6782,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,(R u98 Z1857 98),(R Z3074 u52 52),(R (R Z4857 u8 8) u72 72)⟩,⟨⟨(R Z908 u22 22),Z7139,(R Z908 u22 22),(R Z908 u22 22)⟩,(R u44 Z2229 44),Z3316,Z5361⟩,⟨⟨(R u86 Z1240 86),Z7477,(R u86 Z1240 86),(R u86 Z1240 86)⟩,Z2477,Z3594,Z5958⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z6472,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,(R u91 Z1591 91),(R u54 Z2873 54),(R (R Z4035 u8 8) u72 72)⟩,⟨⟨Z724,Z6827,Z724,Z724⟩,(R u37 Z1970 37),(R u54 Z3172 54),Z4930⟩,⟨⟨Z1003,Z7311,Z1003,Z1003⟩,(R u101 Z2310 101),Z3382,Z5570⟩,⟨⟨(R Z1356 u74 74),Z7544,(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u54 Z2559 54),Z3651,Z6007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z6234,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z1400 27),Z7699,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 Z2682 116),Z3749⟩,⟨⟨(R u91 Z541 91),Z6578,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1653,(R u121 Z2934 121),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z787,Z7060,Z787,Z787⟩,Z2054,Z3265,(R Z5018 u36 36)⟩,⟨⟨(R u21 Z1152 21),Z7375,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u47 Z2395 47),Z3471,Z5748⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6294,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1494 u85 85),Z7807,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R Z2748 u85 85) u118 118),Z3816⟩,⟨⟨(R u44 Z585 44),Z6746,(R u44 Z585 44),(R u44 Z585 44)⟩,(R Z1812 u97 97),(R u121 Z2978 121),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z7107,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u98 Z2160 98),Z3284,Z5327⟩,⟨⟨Z1206,Z7433,Z1206,Z1206⟩,(R u47 Z2445 47),Z3539,Z5819⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z6366,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u86 (R u78 Z1546 78) 86),Z2851,Z3859⟩,⟨⟨(R u78 Z645 78),Z6791,(R u78 Z645 78),(R u78 Z645 78)⟩,(R u37 Z1879 37),(R u57 Z3112 57),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z933 u66 66),Z7150,(R Z933 u66 66),(R Z933 u66 66)⟩,(R u44 Z2236 44),Z3323,Z5370⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7506,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R (R Z2484 u108 108) u111 111),Z3603,Z5974⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z6498,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,Z1606,(R u116 Z2890 116),Z4227⟩,⟨⟨(R u47 Z733 47),Z6833,(R u47 Z733 47),(R u47 Z733 47)⟩,(R u37 Z1974 37),Z3181,Z4947⟩,⟨⟨(R u116 Z1030 116),Z7332,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2329,Z3388,(R Z5613 u36 36)⟩,⟨⟨(R u91 Z1378 91),Z7634,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u116 (R u98 Z2581 98) 116),Z3666,Z6023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6240,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z1422 91),Z7710,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u116 Z2686 116),Z3754⟩,⟨⟨(R u91 Z550 91),Z6624,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2941 121),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z7071,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,(R (R Z2063 u72 72) u102 102),Z3270,Z5026⟩,⟨⟨Z1173,Z7399,Z1173,Z1173⟩,(R u47 Z2403 47),Z3489,(R Z5761 u36 36)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6314,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1501,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z3823⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6767,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R Z1817 u97 97),(R u57 (R u27 Z3003 27) 57),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z7116,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u44 Z2179 44),Z3301,Z5340⟩,⟨⟨(R (R Z1222 u8 8) u22 22),Z7443,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,Z2449,Z3546,Z5847⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z6380,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,(R u27 Z1564 27),Z2856,Z3866⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z6797,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,(R u101 Z1896 101),(R u121 Z3136 121),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),Z7293,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 (R Z2249 u36 36) 44),Z3339,Z5400⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z7514,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u57 Z2490 57),Z3616,Z5986⟩⟩,⟨⟨⟨Z406,Z6504,Z406,Z406⟩,Z1626,Z2894,Z4659⟩,⟨⟨Z755,Z6850,Z755,Z755⟩,(R u101 Z1996 101),(R Z3208 u118 118),(R Z4981 u36 36)⟩,⟨⟨(R u116 Z1035 116),Z7341,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R (R Z2351 u14 14) u38 38),Z3415,Z5647⟩,⟨⟨(R u91 Z1383 91),Z7642,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2616 u52 52),Z3690,Z6112⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z6252,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u91 Z1426 91),Z7732,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2690 116),Z3780⟩,⟨⟨(R u91 Z558 91),Z6732,(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R u121 Z2945 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨(R u78 Z806 78),Z7080,(R u78 Z806 78),(R u78 Z806 78)⟩,(R u121 Z2100 121),Z3274,Z5038⟩,⟨⟨Z1193,Z7405,Z1193,Z1193⟩,(R u47 Z2437 47),Z3496,(R Z5771 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6318,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1521 u14 14) u22 22),Z2811,Z3828⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z6773,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R u116 Z1850 116),(R u121 (R u91 Z3029 91) 121),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z898,Z7122,Z898,Z898⟩,(R (R Z2221 u108 108) u111 111),Z3309,Z5350⟩,⟨⟨(R (R Z1227 u8 8) u22 22),Z7460,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,(R u44 Z2453 44),Z3566,Z5851⟩⟩,⟨⟨⟨Z300,Z6458,Z300,Z300⟩,(R u91 Z1584 91),(R u54 Z2862 54),Z3880⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z6818,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,(R u47 (R u37 Z1960 37) 47),(R u121 Z3150 121),(R (R Z4903 u8 8) u72 72)⟩,⟨⟨Z989,Z7299,Z989,Z989⟩,(R u47 (R u37 Z2287 37) 47),Z3353,Z5530⟩,⟨⟨(R u10 Z1324 10),Z7531,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u121 Z2532 121),Z3644,Z5998⟩⟩,⟨⟨⟨(R Z455 u74 74),Z6526,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1640,(R u116 Z2904 116),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z771,Z6861,Z771,Z771⟩,Z2011,(R u47 Z3219 47),Z4987⟩,⟨⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z7347,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,Z2356,Z3441,(R Z5710 u36 36)⟩,⟨⟨(R u91 Z1388 91),Z7659,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2626 116),Z3696,Z6134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6162,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z1395 27),Z7677,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u116 Z2676 116),Z3745⟩,⟨⟨(R (R u10 Z482 10) u14 14),Z6570,(R (R u10 Z482 10) u14 14),(R (R u10 Z482 10) u14 14)⟩,Z1650,(R u121 Z2931 121),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z777,Z7056,Z777,Z777⟩,(R (R Z2036 u8 8) u36 36),(R Z3260 u111 111),(R Z5013 u36 36)⟩,⟨⟨Z1148,Z7368,Z1148,Z1148⟩,(R Z2376 u102 102),Z3449,Z5736⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6270,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1456 21),Z7786,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u116 Z2699 116),Z3811⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z6739,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,(R Z1787 u36 36),(R u121 Z2973 121),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u78 Z819 78),Z7089,(R u78 Z819 78),(R u78 Z819 78)⟩,(R u44 (R u10 Z2130 10) 44),Z3281,Z5239⟩,⟨⟨(R Z1198 u85 85),Z7426,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u47 (R u44 Z2442 44) 47),Z3524,Z5793⟩⟩,⟨⟨⟨Z149,Z6354,Z149,Z149⟩,(R u86 (R u78 Z1540 78) 86),Z2836,Z3841⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z6784,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,(R u116 (R u98 Z1860 98) 116),(R u116 Z3096 116),(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R Z909 u22 22),Z7143,(R Z909 u22 22),(R Z909 u22 22)⟩,(R u44 Z2230 44),Z3317,(R Z5363 u36 36)⟩,⟨⟨(R u86 Z1242 86),Z7478,(R u86 Z1242 86),(R u86 Z1242 86)⟩,Z2481,Z3596,Z5966⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z6485,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,(R u91 Z1596 91),(R u54 Z2874 54),(R Z4083 u36 36)⟩,⟨⟨Z726,Z6828,Z726,Z726⟩,(R u37 Z1971 37),(R u54 Z3173 54),Z4939⟩,⟨⟨(R u116 Z1022 116),Z7312,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u101 Z2320 101),Z3384,Z5594⟩,⟨⟨(R Z1358 u74 74),Z7545,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R (R Z2565 u34 34) u52 52),Z3661,Z6008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6235,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z1401 27),Z7703,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 Z2683 116),Z3750⟩,⟨⟨(R u91 Z544 91),Z6598,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1656,(R u121 Z2937 121),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z796,Z7066,Z796,Z796⟩,(R (R Z2059 u72 72) u102 102),Z3266,(R Z5020 u36 36)⟩,⟨⟨Z1158,Z7376,Z1158,Z1158⟩,(R u47 Z2398 47),Z3472,Z5749⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6302,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1495 u85 85),(R u54 Z2764 54),Z3817⟩,⟨⟨Z596,Z6747,Z596,Z596⟩,(R Z1813 u97 97),(R u121 Z2980 121),(R (R Z4834 u8 8) u72 72)⟩,⟨⟨(R u1 Z840 1),Z7109,(R u1 Z840 1),(R u1 Z840 1)⟩,(R (R Z2166 u74 74) u108 108),Z3288,Z5328⟩,⟨⟨Z1208,Z7435,Z1208,Z1208⟩,(R u44 Z2446 44),Z3540,Z5820⟩⟩,⟨⟨⟨(R Z165 u36 36),Z6368,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u27 Z1554 27),Z2853,Z3860⟩,⟨⟨(R u78 Z647 78),Z6792,(R u78 Z647 78),(R u78 Z647 78)⟩,(R u37 Z1882 37),(R u57 Z3118 57),(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨⟨(R u27 Z941 27),Z7151,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u44 Z2239 44),Z3325,Z5371⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z7510,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2485 u111 111),Z3604,Z5981⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z6501,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,Z1620,(R u116 Z2891 116),Z4271⟩,⟨⟨Z735,Z6837,Z735,Z735⟩,(R u101 Z1985 101),Z3187,Z4948⟩,⟨⟨(R u116 Z1031 116),Z7334,(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2330,Z3390,Z5628⟩,⟨⟨(R u91 Z1379 91),Z7635,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u116 (R u98 Z2583 98) 116),Z3668,Z6026⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z6246,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z1423 91),Z7711,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u116 Z2687 116),Z3756⟩,⟨⟨(R u91 Z554 91),Z6626,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2942 121),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),Z7073,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u57 Z2076 57),Z3271,Z5029⟩,⟨⟨Z1180,Z7400,Z1180,Z1180⟩,(R u47 Z2404 47),Z3491,(R Z5764 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6315,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1504,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z3824⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6768,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R u98 Z1845 98),(R u57 (R u27 Z3012 27) 57),(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z7117,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u47 Z2188 47),Z3304,Z5341⟩,⟨⟨(R Z1223 u22 22),Z7453,(R Z1223 u22 22),(R Z1223 u22 22)⟩,Z2450,Z3547,Z5848⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z6394,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,(R u27 Z1566 27),Z2857,Z3868⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z6798,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R u121 Z3137 121),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),Z7295,(R u91 Z973 91),(R u91 Z973 91)⟩,Z2276,Z3341,Z5401⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),Z7516,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u121 Z2516 121),Z3619,Z5987⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),Z6510,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1628,Z2895,(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z758,Z6854,Z758,Z758⟩,(R u101 Z1997 101),(R Z3209 u118 118),Z4983⟩,⟨⟨Z1036,Z7342,Z1036,Z1036⟩,(R (R Z2353 u14 14) u38 38),Z3417,Z5648⟩,⟨⟨(R u91 Z1384 91),Z7652,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2618 u52 52),Z3691,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z6258,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z1428 91),Z7770,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2692 116),Z3786⟩,⟨⟨Z565,Z6733,Z565,Z565⟩,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u57 Z2950 57),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R u78 Z807 78),Z7083,(R u78 Z807 78),(R u78 Z807 78)⟩,(R u121 Z2106 121),Z3275,Z5039⟩,⟨⟨Z1194,Z7409,Z1194,Z1194⟩,(R u47 Z2438 47),Z3517,(R Z5772 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6319,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1524 u14 14) u22 22),Z2813,Z3830⟩,⟨⟨Z618,Z6777,Z618,Z618⟩,Z1851,(R u121 (R u91 Z3038 91) 121),(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R Z904 u22 22),Z7126,(R Z904 u22 22),(R Z904 u22 22)⟩,(R u44 Z2224 44),Z3310,Z5352⟩,⟨⟨(R u86 Z1229 86),Z7462,(R u86 Z1229 86),(R u86 Z1229 86)⟩,(R u44 Z2454 44),Z3572,Z5869⟩⟩,⟨⟨⟨Z317,Z6460,Z317,Z317⟩,(R u91 Z1585 91),(R u54 Z2863 54),Z3881⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z6820,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,(R u37 Z1961 37),Z3155,Z4923⟩,⟨⟨Z992,Z7305,Z992,Z992⟩,(R u47 (R u37 Z2291 37) 47),Z3355,Z5540⟩,⟨⟨Z1329,Z7533,Z1329,Z1329⟩,(R Z2537 u97 97),Z3645,Z6000⟩⟩,⟨⟨⟨(R u10 Z462 10),Z6529,(R u10 Z462 10),(R u10 Z462 10)⟩,Z1641,Z2905,(R (R Z4739 u8 8) u72 72)⟩,⟨⟨(R Z772 u111 111),Z6872,(R Z772 u111 111),(R Z772 u111 111)⟩,(R (R Z2032 u36 36) u38 38),Z3233,Z4989⟩,⟨⟨(R u86 (R u70 Z1133 70) 86),Z7351,(R u86 (R u70 Z1133 70) 86),(R u86 (R u70 Z1133 70) 86)⟩,(R u78 Z2362 78),Z3443,(R Z5713 u36 36)⟩,⟨⟨(R u91 Z1390 91),Z7661,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u116 Z2630 116),Z3727,Z6136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6166,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z1398 27),Z7687,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u116 Z2677 116),Z3746⟩,⟨⟨(R (R u10 Z484 10) u14 14),Z6571,(R (R u10 Z484 10) u14 14),(R (R u10 Z484 10) u14 14)⟩,Z1651,(R u121 Z2932 121),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z783,Z7057,Z783,Z783⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z3262 u111 111),(R Z5014 u36 36)⟩,⟨⟨(R u21 Z1150 21),Z7369,(R u21 Z1150 21),(R u21 Z1150 21)⟩,(R u47 Z2383 47),Z3469,Z5737⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6286,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1470,Z7796,Z1470,Z1470⟩,(R u101 Z2738 101),Z3813⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z6740,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,(R Z1788 u36 36),(R u121 Z2975 121),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),Z7093,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u44 (R u10 Z2133 10) 44),Z3282,(R Z5271 u36 36)⟩,⟨⟨Z1199,Z7428,Z1199,Z1199⟩,(R u47 Z2443 47),Z3525,Z5799⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6358,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u86 Z1541 86),Z2839,Z3854⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z6785,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,(R u116 Z1863 116),(R Z3101 u108 108),(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨⟨(R u86 Z916 86),Z7144,(R u86 Z916 86),(R u86 Z916 86)⟩,(R u44 Z2233 44),Z3319,Z5364⟩,⟨⟨(R Z1252 u72 72),Z7503,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R (R Z2482 u108 108) u111 111),Z3598,Z5970⟩⟩,⟨⟨⟨(R Z326 u5 5),Z6486,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u91 Z1597 91),(R u54 Z2875 54),Z4095⟩,⟨⟨Z727,Z6830,Z727,Z727⟩,(R u47 (R u37 Z1972 37) 47),(R u54 Z3175 54),Z4940⟩,⟨⟨(R u116 Z1025 116),Z7314,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z2322 101),Z3385,Z5596⟩,⟨⟨(R u27 Z1364 27),Z7555,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u116 (R u98 Z2570 98) 116),Z3663,Z6021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6236,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z1404 27),Z7704,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2684 116),Z3752⟩,⟨⟨(R u91 Z546 91),Z6606,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1657,(R u121 Z2939 121),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z7068,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,(R (R Z2060 u72 72) u102 102),Z3268,Z5021⟩,⟨⟨(R u21 Z1163 21),Z7386,(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u47 Z2401 47),Z3475,Z5750⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6306,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1498 u85 85),(R u54 (R (R Z2774 u38 38) u53 53) 54),Z3818⟩,⟨⟨Z608,Z6764,Z608,Z608⟩,(R Z1814 u97 97),(R u121 Z2981 121),(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z7110,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u44 Z2172 44),Z3298,Z5329⟩,⟨⟨Z1210,Z7436,Z1210,Z1210⟩,(R u44 Z2447 44),Z3543,Z5821⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6370,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u27 Z1558 27),Z2854,Z3861⟩,⟨⟨(R u78 Z648 78),Z6794,(R u78 Z648 78),(R u78 Z648 78)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R u57 Z3124 57),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),Z7161,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u44 Z2242 44),Z3326,Z5372⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z7511,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R Z2486 u108 108) u111 111),Z3613,Z5982⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z6502,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,Z1621,(R u116 Z2892 116),(R Z4383 u36 36)⟩,⟨⟨(R u47 Z739 47),Z6838,(R u47 Z739 47),(R u47 Z739 47)⟩,(R u101 Z1987 101),(R Z3205 u118 118),Z4949⟩,⟨⟨(R u116 Z1033 116),Z7335,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z2341,Z3412,Z5630⟩,⟨⟨(R u91 Z1380 91),Z7637,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u98 Z2587 98),Z3670,Z6106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1424 91),Z7721,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2688 116),Z3757⟩,⟨⟨(R u91 Z555 91),Z6666,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2943 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z7074,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,(R u121 Z2093 121),Z3272,Z5033⟩,⟨⟨Z1183,Z7402,Z1183,Z1183⟩,Z2435,Z3493,(R Z5765 u36 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6316,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1507,(R u54 (R (R Z2779 u22 22) u38 38) 54),Z3825⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6770,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R u116 (R u98 Z1847 98) 116),(R u57 (R u27 Z3014 27) 57),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨(R Z878 u85 85),Z7119,(R Z878 u85 85),(R Z878 u85 85)⟩,(R (R Z2217 u108 108) u111 111),Z3305,Z5345⟩,⟨⟨(R (R Z1224 u8 8) u22 22),Z7455,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,Z2451,Z3550,Z5849⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z6398,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R u27 Z1571 27),Z2859,Z3874⟩,⟨⟨(R u78 (R u70 Z706 70) 78),Z6800,(R u78 (R u70 Z706 70) 78),(R u78 (R u70 Z706 70) 78)⟩,Z1958,(R u121 Z3143 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),Z7296,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u47 (R u37 Z2278 37) 47),Z3351,Z5417⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z7520,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u121 Z2523 121),Z3620,Z5994⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),Z6511,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1629,(R u116 Z2902 116),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z761,Z6855,Z761,Z761⟩,(R u101 Z2000 101),(R Z3210 u118 118),Z4984⟩,⟨⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z7344,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,(R (R Z2354 u14 14) u38 38),Z3418,Z5691⟩,⟨⟨(R u91 Z1385 91),Z7654,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u116 Z2621 116),Z3692,Z6122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6261,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1430 91),Z7774,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u116 Z2693 116),Z3789⟩,⟨⟨(R u10 Z567 10),Z6734,(R u10 Z567 10),(R u10 Z567 10)⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R u57 Z2951 57),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z810,Z7084,Z810,Z810⟩,(R u121 Z2109 121),Z3277,Z5040⟩,⟨⟨(R Z1195 u85 85),Z7410,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u47 Z2439 47),Z3519,(R Z5773 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6320,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1526 u14 14) u22 22),(R Z2827 u53 53),Z3832⟩,⟨⟨Z634,Z6779,Z634,Z634⟩,(R u116 Z1854 116),(R u121 (R u91 Z3040 91) 121),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R Z905 u22 22),Z7127,(R Z905 u22 22),(R Z905 u22 22)⟩,(R u44 Z2226 44),Z3314,Z5356⟩,⟨⟨(R u86 Z1231 86),Z7466,(R u86 Z1231 86),(R u86 Z1231 86)⟩,Z2475,Z3574,Z5870⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z6462,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,(R u91 Z1586 91),Z2867,Z3888⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z6821,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,(R u37 Z1962 37),Z3158,Z4926⟩,⟨⟨Z995,Z7306,Z995,Z995⟩,(R u37 Z2296 37),Z3357,Z5568⟩,⟨⟨(R Z1354 u74 74),Z7537,(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2541,Z3647,Z6005⟩⟩,⟨⟨⟨(R u10 Z475 10),Z6530,(R u10 Z475 10),(R u10 Z475 10)⟩,Z1642,(R Z2909 u118 118),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨(R Z773 u111 111),Z6873,(R Z773 u111 111),(R Z773 u111 111)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3239,Z5004⟩,⟨⟨(R u86 (R u70 Z1135 70) 86),Z7352,(R u86 (R u70 Z1135 70) 86),(R u86 (R u70 Z1135 70) 86)⟩,(R u78 Z2368 78),Z3445,(R Z5714 u36 36)⟩,⟨⟨(R u91 Z1391 91),Z7665,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2646,Z3729,Z6138⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19894 ok19894)
