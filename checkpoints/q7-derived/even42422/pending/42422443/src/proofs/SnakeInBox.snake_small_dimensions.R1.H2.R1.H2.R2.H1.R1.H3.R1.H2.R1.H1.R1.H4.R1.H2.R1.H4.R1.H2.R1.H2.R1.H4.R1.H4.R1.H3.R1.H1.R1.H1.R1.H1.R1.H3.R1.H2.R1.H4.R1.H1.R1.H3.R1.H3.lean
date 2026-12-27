import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s34459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 57349) (lf 57349)) (node (lf 3020201997) (lf 8412499016312405999656) (lf 3020201997) (lf 3020201997)) (node (lf 958549) (lf 1071955128611618852) (lf 958549) (lf 958549)) (node (lf 111830139851395718072385586) (lf 990895278289027086) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122891) (lf 864777999202385950) (lf 122891) (lf 122891)) (node (lf 2023609) (lf 9150620983040286703660) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520860) (lf 1044956071842349148) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114816731) (lf 9445624763136495632410) (lf 17114816731) (lf 17114816731))) (node (node (lf 8043618172539944263818) (lf 810742501127651372) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557073053) (lf 9372081002112122585152) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638241507) (lf 8191201120230085984264) (lf 15638241507) (lf 15638241507)) (node (lf 141304359002337) (lf 999902477677985834) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 55528894341157) (lf 9297915703657241051164) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 90163376324622) (lf 15638077641) (lf 15638077641)) (node (lf 16040960235) (lf 8191201122429109239820) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 8781587036667273412678) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 1062952877763625100) (lf 900825489865179176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553853078) (lf 130849870561322) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056518695862450) (lf 1062963868517138446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9961593097067773902854) (lf 1144009972192886830) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8120639529) (lf 1008916279371497518) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918370892693662) (lf 1153052358504087662) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768221) (lf 8781695098869074690074) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6241361933) (lf 864790094702706740) (lf 6241361933) (lf 6241361933)) (node (lf 12953575599) (lf 139654084493438) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616103) (lf 9445723832432693313544) (lf 61029942616103) (lf 61029942616103)) (node (lf 9482761497348356702400) (lf 1071971067906097194) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8412526040113556504708) (lf 8265006121918684200988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794187) (lf 114357195898894) (lf 1794187) (lf 1794187)) (node (lf 130307900350637) (lf 9445669791436188024844) (lf 130307900350637) (lf 130307900350637)) (node (lf 3326257) (lf 8191345275000580702288) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 3154485289) (lf 1080987067146305576) (lf 3154485289) (lf 3154485289)) (node (lf 6376087579) (lf 1153024867290284083) (lf 6376087579) (lf 6376087579)) (node (lf 991351) (lf 1153051255569743886) (lf 991351) (lf 991351))) (node (node (lf 945853788618670227) (lf 1135030260728823904) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124558541550665754) (lf 8265006135112823734324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313297) (lf 990866690986328072) (lf 70925010313297) (lf 70925010313297)) (node (lf 9335178535360133824700) (lf 8560136017098110894116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2080595983) (lf 139651399745662) (lf 2080595983) (lf 2080595983)) (node (lf 106115624304824) (lf 806229004821676040) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870068535266164902) (lf 1044912086343335948) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260685) (lf 7674737350748855124028) (lf 3260685) (lf 3260685))) (node (node (lf 2751766537) (lf 6641584558137745408030) (lf 2751766537) (lf 2751766537)) (node (lf 14966989007) (lf 140749501890574) (lf 14966989007) (lf 14966989007)) (node (lf 13503584176538181550126) (lf 738675003700232206) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3195197) (lf 9445732885811436437596) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 1466515) (lf 9297969755648862617644) (lf 1466515) (lf 1466515)) (node (lf 68725987057693) (lf 1071965574978715718) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521933496) (lf 1062934181702877210) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671546503) (lf 131951865561116) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311917) (lf 963880284305670208) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589652176) (lf 7305649318299359805448) (lf 140752589652176) (lf 140752589652176)) (node (lf 9445881518900173848766) (lf 8191345250811324891172) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6510092317) (lf 139654084100222) (lf 6510092317) (lf 6510092317)) (node (lf 12027736550504854511682) (lf 806234502648332300) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789388489) (lf 8191093036038052151308) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195163) (lf 8781641074365243818044) (lf 3195163) (lf 3195163))) (node (node (lf 90067113590792198824411146) (lf 1080987066475216926) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353737) (lf 1112519960179884058) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363565) (lf 999889283538255886) (lf 141303419363565) (lf 141303419363565)) (lf 3260747)))) (node (node (node (node (lf 155655) (lf 3211615) (lf 155655) (lf 155655)) (node (lf 7315234829) (lf 9297942731852075089960) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283858) (lf 108863664209962) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007251) (lf 1071960072789655566) (lf 2007251) (lf 2007251))) (node (node (lf 1269899) (lf 864783496760524840) (lf 1269899) (lf 1269899)) (node (lf 1564839) (lf 1080962878292787246) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 1071977669606621276) (lf 69825364451359) (lf 69825364451359)) (node (lf 9372081034554964132026) (lf 8707800036183045177370) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 237595) (lf 963864888458526764) (lf 237595) (lf 237595)) (node (lf 139100905971869) (lf 1117010368754810966) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906709733) (lf 9445579717244617195528) (lf 15906709733) (lf 15906709733)) (node (lf 141304358772929) (lf 1153024867290284074) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88255274414894044227608580) (lf 8264916049926136627228) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1044949476249747592) (lf 12012830734) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846282987) (lf 7674737324360576057356) (lf 16846282987) (lf 16846282987)) (node (lf 3522857) (lf 8707854103567829532742) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 3154468879) (lf 1080969474959999016) (lf 3154468879) (lf 3154468879)) (node (lf 8120967253) (lf 1112497972228702268) (lf 8120967253) (lf 8120967253)) (node (lf 8389566549) (lf 1044956066809085966) (lf 8389566549) (lf 8389566549))) (node (node (lf 14026907785) (lf 1116998270033264704) (lf 14026907785) (lf 14026907785)) (node (lf 12416622745) (lf 1117002670428586030) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051153) (lf 630578717441228808) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719069) (lf 891802890870800420) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6241624093) (lf 131953878827066) (lf 6241624093) (lf 6241624093)) (node (lf 12819325087) (lf 1135039062526099552) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798886) (lf 8781695088973470040072) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 1062970465587003434) (lf 3318163) (lf 3318163))) (node (node (lf 6912598055) (lf 1008916278163537948) (lf 6912598055) (lf 6912598055)) (node (lf 5436465223) (lf 120954265763854) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091565) (lf 8781641047976964751372) (lf 139104396091565) (lf 139104396091565)) (node (lf 3473717) (lf 9445723872015111913552) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 1369129474180087848) (lf 1117024660258488360) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14832853203) (lf 936857586157355078) (lf 14832853203) (lf 14832853203)) (node (lf 2040055) (lf 7305649328194964455450) (lf 2040055) (lf 2040055))) (node (node (lf 1243039680132513810) (lf 1135043454868357240) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 855787295844221082) (lf 963880283500363828) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 794705) (lf 1071931485486956552) (lf 794705) (lf 794705)) (node (lf 115457138711704186634747998) (lf 7674737337554715590692) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 4228112399) (lf 1117009266021957716) (lf 4228112399) (lf 4228112399)) (node (lf 140750441906360) (lf 846775145363636232) (lf 140750441906360) (lf 140750441906360)) (node (lf 66527500754985) (lf 6051225687487578062860) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211535) (lf 8707755018878469062716) (lf 3211535) (lf 3211535))) (node (node (lf 7046766601) (lf 7084324430306089467934) (lf 7046766601) (lf 7046766601)) (node (lf 16040845519) (lf 98416625795098) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090799) (lf 936833390257324046) (lf 132507192090799) (lf 132507192090799)) (node (lf 3326269) (lf 8781713149551467921500) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1188972292462395396) (lf 3539327) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103916265447589) (lf 7822284272944942678060) (lf 103916265447589) (lf 103916265447589)) (node (lf 12839492372788973043740) (lf 1112510068198965328) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615723) (lf 7674692296060883664922) (lf 8389615723) (lf 8389615723))) (node (node (lf 12349284502) (lf 783713206781984798) (lf 12349284502) (lf 12349284502)) (node (lf 95509714830349899919622172) (lf 8265105220901695832128) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15369789603) (lf 8707601867903835865096) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841345) (lf 8560289139485441769508) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1297089473536049180) (lf 8264852999531353325596) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 127008023044231) (lf 891811141905858572) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803241) (lf 9445471633052583362572) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326235) (lf 8781650081564498575420) (lf 3326235) (lf 3326235))) (node (node (lf 1417261) (lf 7084324435803647606824) (lf 1417261) (lf 1417261)) (node (lf 1080987069898670280) (lf 891811143516471332) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419363537) (lf 1153011673150554126) (lf 141303419363537) (lf 141303419363537)) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3342687) (lf 548883) (lf 548883)) (node (lf 103915460010125) (lf 8264952085320225423400) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376054855) (lf 120952453488682) (lf 6376054855) (lf 6376054855)) (node (lf 2023635) (lf 999907975236206606) (lf 2023635) (lf 2023635))) (node (node (lf 1206988891270258698) (lf 864785695783780396) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 2023591) (lf 9150422825756193669166) (lf 2023591) (lf 2023591)) (node (lf 123710025195735) (lf 1062977067421630568) (lf 123710025195735) (lf 123710025195735)) (node (lf 68727731888189) (lf 8560280126788628873242) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1946378253) (lf 1135001674298916908) (lf 1946378253) (lf 1946378253)) (node (lf 9298023808193998979228) (lf 1117015866312949856) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413)) (node (lf 141304224686273) (lf 1044943972181000234) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 95119098552453) (lf 1080959578549895196) (lf 95119098552453) (lf 95119098552453)) (node (lf 647179) (lf 103362079457294) (lf 647179) (lf 647179)) (node (lf 68726792429613) (lf 8707754992490189996044) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309867) (lf 8707863110767084290118) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73733) (lf 3162479) (lf 73733) (lf 73733)) (node (lf 7449468943) (lf 963880282695057448) (lf 7449468943) (lf 7449468943)) (node (lf 189124053827668) (lf 999902483382517820) (lf 189124053827668) (lf 189124053827668)) (node (lf 16712114389) (lf 1044957166320730126) (lf 16712114389) (lf 16712114389))) (node (node (lf 1704076) (lf 123158724870211) (lf 1704076) (lf 1704076)) (node (lf 16711688377) (lf 1080987067548958766) (lf 16711688377) (lf 16711688377)) (node (lf 8657838175) (lf 8190984947447971807240) (lf 8657838175) (lf 8657838175)) (node (lf 139104664527069) (lf 1044925280483098660) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719730843) (lf 1116998270905679936) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325151) (lf 1117024664419237990) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777095) (lf 693631310173945868) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211529) (lf 1062971565098647594) (lf 3211529) (lf 3211529))) (node (node (lf 11342766215) (lf 8265105201110486532124) (lf 11342766215) (lf 11342766215)) (node (lf 6375989319) (lf 127555362160654) (lf 6375989319) (lf 6375989319)) (node (lf 1135039063399415980) (lf 8781650055176219508748) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3424567) (lf 9445732879214366670928) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 167130062749736) (lf 7084333445201925619756) (lf 167130062749736) (lf 167130062749736)) (node (lf 16846151899) (lf 999907980940656710) (lf 16846151899) (lf 16846151899)) (node (lf 2039929) (lf 8560027925209495666714) (lf 2039929) (lf 2039929))) (node (node (lf 2080563219) (lf 774704908015599644) (lf 2080563219) (lf 2080563219)) (node (lf 1548349) (lf 1117024661063794740) (lf 1548349) (lf 1548349)) (node (lf 141302345490653) (lf 6936669400828223897608) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985951) (lf 8707755005684329529380) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 86441664369572064459407374) (lf 131956428963936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15369674953) (lf 1112516660436992008) (lf 15369674953) (lf 15369674953)) (node (lf 132506789404901) (lf 8559982881516640485388) (lf 132506789404901) (lf 132506789404901)) (node (lf 3326223) (lf 8191291220809935880252) (lf 3326223) (lf 3326223))) (node (node (lf 128104447385737) (lf 900815593589293086) (lf 128104447385737) (lf 128104447385737)) (node (lf 184724396580942) (lf 936833392875012122) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773485287) (lf 1062934181702746126) (lf 140203773485287) (lf 140203773485287)) (node (lf 3211591) (lf 8781713150650979549278) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13490004103) (lf 105563317952576) (lf 13490004103) (lf 13490004103)) (node (lf 1098981675319574692) (lf 1008916279237279788) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139103053766869) (lf 1044949474772582480) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523833435) (lf 8781496940485470027802) (lf 8523833435) (lf 8523833435))) (node (node (lf 1269787) (lf 131951999778846) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 9298167925027583557696) (lf 106115557187741) (lf 106115557187741)) (node (lf 1053968771944571042) (lf 936823494652805128) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 70926889590881) (lf 8707908128071660404772) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 2885984291) (lf 6862945485923151052828) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575462789254) (lf 1112511163147206668) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1925227) (lf 990868890009813004) (lf 1925227) (lf 1925227)) (node (lf 3244321) (lf 9445777904215524180028) (lf 3244321) (lf 3244321))) (node (node (lf 7315234859) (lf 1080958479843557416) (lf 7315234859) (lf 7315234859)) (node (lf 14295916691) (lf 999889283538378788) (lf 14295916691) (lf 14295916691)) (node (lf 141303419314385) (lf 120952453414926) (lf 141303419314385) (lf 141303419314385)) (lf 3293521)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 103365704188044) (lf 8264979106917989695528) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609976631495) (lf 129754385449002) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 1153030364848504846) (lf 2056371) (lf 2056371))) (node (node (lf 11611119757) (lf 1144008872681259052) (lf 11611119757) (lf 11611119757)) (node (lf 3825639465) (lf 8412580084404233699374) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194702) (lf 1071986461069115443) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68727329366109) (lf 8560289133987883630618) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 237581) (lf 109962840965166) (lf 237581) (lf 237581)) (node (lf 4228341791) (lf 1117018065336205412) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 8191345235418162102280) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171700928) (lf 990906273405468714) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 6641602578041397330052) (lf 7896017197248293535772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794255) (lf 108859637678094) (lf 1794255) (lf 1794255)) (node (lf 13429788191944845590572) (lf 8191291194421656813580) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211569) (lf 8781695123058330501190) (lf 3211569) (lf 3211569)))) (node (node (node (lf 303109) (lf 3309935) (lf 303109) (lf 303109)) (node (lf 130854635823270) (lf 131954818482216) (lf 130854635823270) (lf 130854635823270)) (node (lf 8255152219) (lf 1062952878165819452) (lf 8255152219) (lf 8255152219)) (node (lf 16980549813) (lf 1062977062656868366) (lf 16980549813) (lf 16980549813))) (node (node (lf 188435) (lf 131956428505099) (lf 188435) (lf 188435)) (node (lf 1531963) (lf 1117024660661141550) (lf 1531963) (lf 1531963)) (node (lf 8657838175) (lf 74769609375752) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345131228) (lf 7305757420083579682852) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 120958896808090) (lf 126457260212326) (lf 120958896808090) (lf 120958896808090)) (node (lf 8657575997) (lf 135802974158899) (lf 8657575997) (lf 8657575997)) (node (lf 131407143297191) (lf 891789696731037708) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326217) (lf 1153049056546455594) (lf 3326217) (lf 3326217))) (node (node (lf 15503515783) (lf 1080989265364287516) (lf 15503515783) (lf 15503515783)) (node (lf 6375989263) (lf 135805524606990) (lf 6375989263) (lf 6375989263)) (node (lf 69826438291503) (lf 9445777877827245113356) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391803) (lf 9445804936808404729936) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 417811) (lf 9150368781461153497132) (lf 417811) (lf 417811)) (node (lf 9224371956933029675162) (lf 1062958375723958342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445950943288) (lf 936833390257455130) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893319) (lf 109961633005596) (lf 10268893319) (lf 10268893319)) (node (lf 33539064504349) (lf 9371810782835944980538) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709958095056) (lf 8707556831907562078216) (lf 123709958095056) (lf 123709958095056)) (node (lf 140204578693311) (lf 8560226089090658467876) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 122058542669974) (lf 131956697399396) (lf 122058542669974) (lf 122058542669974)) (node (lf 15302459524) (lf 1153019920025387016) (lf 15302459524) (lf 15302459524)) (node (lf 132506789404873) (lf 6936714439023520940044) (lf 132506789404873) (lf 132506789404873)) (node (lf 3277077) (lf 9445669817824467091516) (lf 3277077) (lf 3277077))) (node (node (lf 1044936279962468488) (lf 1008916278297755678) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 22549364817) (lf 1112516661644951578) (lf 22549364817) (lf 22549364817)) (node (lf 9372026984762365821102) (lf 846766893925957646) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3342663))) (node (node (node (lf 13490135177) (lf 774704907143184412) (lf 13490135177) (lf 13490135177)) (node (lf 1515699) (lf 1080987067414741036) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 1071971067906097203) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599019) (lf 8191246166121964421146) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957988797898440714) (lf 954855490180513832) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021037) (lf 1135039060378615872) (lf 139100906021037) (lf 139100906021037)) (node (lf 64328745951333) (lf 1071931485487185928) (lf 64328745951333) (lf 64328745951333)) (node (lf 14167680482238421467232) (lf 9445804912619148918820) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 15235063971) (lf 8412471988117571960860) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 1071955127001006092) (lf 13490512009) (lf 13490512009)) (node (lf 7315742763) (lf 1071933684510441484) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 8117504250012521594950) (lf 3178789) (lf 3178789))) (node (node (lf 33538124898317) (lf 6641611585233067819048) (lf 33538124898317) (lf 33538124898317)) (node (lf 1744981) (lf 1112516662316040228) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804368) (lf 130849266024462) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3277145))))) (node (node (node (node (node (lf 155653) (lf 3293533) (lf 155653) (lf 155653)) (node (lf 7315234853) (lf 8486285992607378423848) (lf 7315234853) (lf 7315234853)) (node (lf 7852499029) (lf 1153019921904435236) (lf 7852499029) (lf 7852499029)) (node (lf 2023669) (lf 999902477677985806) (lf 2023669) (lf 2023669))) (node (node (lf 221195) (lf 109961767116830) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 1135039059036438572) (lf 1564851) (lf 1564851)) (node (lf 1135028616763703452) (lf 1112516666074136668) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816699) (lf 8117504225823265783834) (lf 17114816699) (lf 17114816699))) (node (node (lf 8043618171440365453450) (lf 864785696656195628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 1008923977697722454) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676963) (lf 8560136001704948105224) (lf 15906676963) (lf 15906676963)) (node (lf 141304359002305) (lf 1044938474622779434) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88253503491431971867082756) (lf 9371702679952213475356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399305) (lf 98417296834574) (lf 14027399305) (lf 14027399305)) (node (lf 15906726115) (lf 8707709956493916209164) (lf 15906726115) (lf 15906726115)) (node (lf 3326245) (lf 9445669823322025230406) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335431) (lf 3457387) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 7822284270745919422504) (lf 1433647) (lf 1433647)) (node (lf 6510272597) (lf 135805658841130) (lf 6510272597) (lf 6510272597)) (node (lf 8389599349) (lf 1071971067906097166) (lf 8389599349) (lf 8389599349))) (node (node (lf 9961593105863866925062) (lf 131953878720570) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11511308769138242388008) (lf 1026930677881012270) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9371950412022486253726) (lf 1153057310265835630) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139105067180253) (lf 8781713113267584204826) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6241624093) (lf 1008905282778824756) (lf 6241624093) (lf 6241624093)) (node (lf 12953575583) (lf 1080987070099095636) (lf 12953575583) (lf 12953575583)) (node (lf 57731273252903) (lf 8707863076682223829000) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162371) (lf 1153035862406725674) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113757855876) (lf 1080969474154692636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925259) (lf 135803645329422) (lf 1925259) (lf 1925259)) (node (lf 139104127639725) (lf 8191345237617185357836) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375413) (lf 8560280156475442823248) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1155205) (lf 3424627) (lf 1155205) (lf 1155205)) (node (lf 4362461229) (lf 9150593959243499175976) (lf 4362461229) (lf 4362461229)) (node (lf 6107586587) (lf 1153024870713393212) (lf 6107586587) (lf 6107586587)) (node (lf 1040503) (lf 1153052355081388046) (lf 1040503) (lf 1040503))) (node (node (lf 5704687645) (lf 1144037459983581280) (lf 5704687645) (lf 5704687645)) (node (lf 94905178124557991190806554) (lf 9150449850652492824628) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321745) (lf 999873890375286792) (lf 6510321745) (lf 6510321745)) (node (lf 9445872510601273245884) (lf 8707709969688055742500) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4228112411) (lf 963886878691082324) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231151800) (lf 1112473779482869768) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 1062926485121253388) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 8117459208518689669180) (lf 3293453) (lf 3293453))) (node (node (lf 7046766629) (lf 1080956280149180446) (lf 7046766629) (lf 7046766629)) (node (lf 16040730831) (lf 140754065293326) (lf 16040730831) (lf 16040730831)) (node (lf 110621361574202983892762670) (lf 84665214124046) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3244349) (lf 8707908158857985982556) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1188972292462395396) (lf 3383707) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1482805) (lf 7084387488397454164012) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861204) (lf 1153030368271532102) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315186360) (lf 1071941381091835930) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429708439) (lf 1116978479696379932) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311901) (lf 1008916280579457088) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913040483) (lf 8117306057544056471560) (lf 6913040483) (lf 6913040483)) (node (lf 2105473) (lf 8560280132286187012132) (lf 2105473) (lf 2105473))) (node (node (lf 158333969612828) (lf 6420178592157042720796) (lf 158333969612828) (lf 158333969612828)) (node (lf 12027664488512300269574) (lf 1112479277309526028) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388457) (lf 8560027917512914272268) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244315) (lf 9445723861019995635772) (lf 3244315) (lf 3244315))) (node (node (lf 90068884478223274941366282) (lf 6420241649148895789096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206729) (lf 98417296883748) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107217) (lf 1044925280483049486) (lf 132507192107217) (lf 132507192107217)) (lf 3293515)))) (node (node (node (node (lf 286727) (lf 3244383) (lf 286727) (lf 286727)) (node (lf 33538124849165) (lf 9371729708147047514152) (lf 33538124849165) (lf 33538124849165)) (node (lf 1761367) (lf 135802974158890) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 1153024867290284046) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 864783491928686632) (lf 1155085) (lf 1155085)) (node (lf 1564823) (lf 9150395804158429397038) (lf 1564823) (lf 1564823)) (node (lf 69825364418639) (lf 1062971569863491678) (lf 69825364418639) (lf 69825364418639)) (node (lf 2072701) (lf 8781587012478017601562) (lf 2072701) (lf 2072701))) (node (node (lf 1946378253) (lf 1008900884732313644) (lf 1946378253) (lf 1946378253)) (node (lf 139100905906333) (lf 1135024767264325718) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307766132901) (lf 8117459179931387346952) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224751857) (lf 936857579513495594) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 125905424130211) (lf 6641611578635998052380) (lf 125905424130211) (lf 125905424130211)) (node (lf 647235) (lf 16576233486) (lf 647235) (lf 647235)) (node (lf 1126030764565946594) (lf 8117459182130410602508) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3162411) (lf 8781641079862801956934) (lf 3162411) (lf 3162411)))) (node (node (node (lf 729663413244969092) (lf 3260781) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7449468971) (lf 9150449844055423057960) (lf 7449468971) (lf 7449468971)) (node (lf 189122443133012) (lf 936852088599216188) (lf 189122443133012) (lf 189122443133012)) (node (lf 8389566517) (lf 1062970465587003406) (lf 8389566517) (lf 8389566517))) (node (node (lf 1147016) (lf 1135012668542779456) (lf 1147016) (lf 1147016)) (node (lf 16711622837) (lf 1144024268192858158) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329693) (lf 7305541231908302716936) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224653533) (lf 936838887815594020) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569869) (lf 109964048924736) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325179) (lf 1144046261780856928) (lf 17114325179) (lf 17114325179)) (node (lf 108203214755541699262988326) (lf 8781713103371979554824) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 1071977664975962154) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 1035937875927810076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 122057803939854) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 9445723834631716569100) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522869) (lf 8560289163674697580624) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 1369129474180087848) (lf 9298275998224501112872) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 16846135515) (lf 1112503470458011718) (lf 16846135515) (lf 16846135515)) (node (lf 2089207) (lf 7674584209669826576410) (lf 2089207) (lf 2089207))) (node (node (lf 1243039680132431876) (lf 1144050654123114616) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 1126004373065261234) (lf 1080981570393391156) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1056865) (lf 1152996279987585032) (lf 1056865) (lf 1056865)) (node (lf 115457138711704186634747966) (lf 8117459195324550135844) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6375596047) (lf 1008923974476496982) (lf 6375596047) (lf 6375596047)) (node (lf 581699) (lf 1112497968739041288) (lf 581699) (lf 581699)) (node (lf 66527500738601) (lf 7305604284502109274124) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244303) (lf 8781541995173441486908) (lf 3244303) (lf 3244303))) (node (node (lf 89464347826474012186542088) (lf 900814494077648926) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1071978771065200838) (lf 135800021139482) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140203907735783) (lf 990876586591076366) (lf 140203907735783) (lf 140203907735783)) (node (lf 3350935) (lf 9445804943405474496604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 145138219294724) (lf 3309953) (lf 145138219294724) (lf 145138219294724)) (node (lf 846777897163571364) (lf 8265006130714777223212) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12839492374438441811996) (lf 999913472794427443) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615707) (lf 8191201130125690634266) (lf 8389615707) (lf 8389615707))) (node (node (lf 101165338640520) (lf 864778000074801182) (lf 101165338640520) (lf 101165338640520)) (node (lf 95509714830349899516968988) (lf 1080981571198697536) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772475619) (lf 8781388844198808289288) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808609) (lf 8707863092075386617892) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 158336117375006) (lf 1080950782456741916) (lf 158336117375006) (lf 158336117375006)) (node (lf 1035945575865450695) (lf 1112497969007476748) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 132506789159081) (lf 846753699786473484) (lf 132506789159081) (lf 132506789159081)) (node (lf 3440927) (lf 9445732868219250393148) (lf 3440927) (lf 3440927))) (node (node (lf 3020251173) (lf 900814494748737576) (lf 3020251173) (lf 3020251173)) (node (lf 6107619411) (lf 936847139790258212) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347177) (lf 103358119886862) (lf 141303419347177) (lf 141303419347177)) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 130304812884133) (lf 8412526037910170271784) (lf 130304812884133) (lf 130304812884133)) (node (lf 6376054807) (lf 120958292295722) (lf 6376054807) (lf 6376054807)) (node (lf 2023603) (lf 1044943972181000206) (lf 2023603) (lf 2023603))) (node (node (lf 9887652997285959254020) (lf 109962706640940) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 2023575) (lf 9297996778346138517550) (lf 2023575) (lf 2023575)) (node (lf 140202833862871) (lf 1112518865902731368) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492573) (lf 8707854079378573721626) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4093878299) (lf 1144008873553674284) (lf 4093878299) (lf 4093878299)) (node (lf 4362592287) (lf 1135030264822464608) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 8191291192222633558024) (lf 15906676901) (lf 15906676901)) (node (lf 141303956250817) (lf 1062958370958917674) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 125905692598437) (lf 9150368772665060474908) (lf 125905692598437) (lf 125905692598437)) (node (lf 745539) (lf 135802302988302) (lf 745539) (lf 745539)) (node (lf 1639378441399517284) (lf 8781541968785162420236) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326251) (lf 8781650087062056714310) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810447) (lf 1008916278968844328) (lf 61026049810447) (lf 61026049810447)) (node (lf 1794139) (lf 999902479355985980) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 1062971565098647566) (lf 16712114357) (lf 16712114357))) (node (node (lf 1704072) (lf 126457260105830) (lf 1704072) (lf 1704072)) (node (lf 12416524441) (lf 9150593962542034059310) (lf 12416524441) (lf 12416524441)) (node (lf 794719) (lf 8781280757807751200776) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 1062939679261016100) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730829) (lf 1135012669415194688) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 1135043461646352504) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 738667307118739468) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227913) (lf 1071978764487606314) (lf 3227913) (lf 3227913))) (node (node (lf 15503532199) (lf 1080981568782778396) (lf 15503532199) (lf 15503532199)) (node (lf 7449731143) (lf 127551335628814) (lf 7449731143) (lf 7449731143)) (node (lf 1135037413930598572) (lf 9445732841830971326476) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3522871) (lf 8707908152260916215888) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 434227) (lf 900815594528817196) (lf 434227) (lf 434227)) (node (lf 14967070875) (lf 1112511167039520838) (lf 14967070875) (lf 14967070875)) (node (lf 8121131113) (lf 8707601877799440515098) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838659591) (lf 783712107270357020) (lf 5838659591) (lf 5838659591)) (node (lf 35738222026805) (lf 8265006138411358617658) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345490641) (lf 8117261021547782684680) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358887647) (lf 8781541981979301953572) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 104464276209814) (lf 1117015863091724384) (lf 104464276209814) (lf 104464276209814)) (node (lf 15369576581) (lf 1062947927477813256) (lf 15369576581) (lf 15369576581)) (node (lf 136904835916005) (lf 8781343810401557757964) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178773) (lf 8560226102284798001212) (lf 3178773) (lf 3178773))) (node (node (lf 828755251310133384) (lf 1080959578684112926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 22549241934) (lf 990890334647713818) (lf 22549241934) (lf 22549241934)) (node (lf 9372026984762366017742) (lf 1071941381091704846) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3227975) (lf 9445804944504986124382) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10268778629) (lf 13423018123) (lf 10268778629) (lf 10268778629)) (node (lf 466983) (lf 131954818514988) (lf 466983) (lf 466983)) (node (lf 121510733455517) (lf 1112516665268830288) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523833403) (lf 9445579727140221845530) (lf 8523833403) (lf 8523833403))) (node (node (lf 85231410240267290920763402) (lf 783718704340123688) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139101174472891) (lf 9298194946625347829824) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876069) (lf 990866690986557448) (lf 1876069) (lf 1876069)) (node (lf 70926889590849) (lf 8781695104366632828964) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6644080675) (lf 7084306414808068325404) (lf 6644080675) (lf 6644080675)) (node (lf 1035945575865442438) (lf 1044933529236733964) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449976939) (lf 999876089398771724) (lf 7449976939) (lf 7449976939)) (node (lf 3277089) (lf 8781713131959281877052) (lf 3277089) (lf 3277089))) (node (node (lf 33538124898341) (lf 9150359772062875484200) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698602707) (lf 1044925280483172388) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731837160) (lf 122052099260430) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 129754989961380) (lf 8412553059507934543912) (lf 129754989961380) (lf 129754989961380)) (node (lf 1108007568553951430) (lf 135805524607018) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859795) (lf 990906273405468686) (lf 1859795) (lf 1859795))) (node (node (lf 774704907278172292) (lf 837765197531136046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8120639541) (lf 8486367060699206123566) (lf 8120639541) (lf 8120639541)) (node (lf 8265145767599913156766) (lf 1071986465699643500) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68726792364093) (lf 8707863086577828479002) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 499741) (lf 1008901984243941422) (lf 499741) (lf 499741)) (node (lf 8523341883) (lf 131956832010342) (lf 8523341883) (lf 8523341883)) (node (lf 61029942616163) (lf 8560280116893024223240) (lf 61029942616163) (lf 61029942616163)) (node (lf 9482770506747171569856) (lf 999913472794427434) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8412526040113757855906) (lf 1080962877084827676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925327) (lf 135802974158862) (lf 1925327) (lf 1925327)) (node (lf 1639378441399468076) (lf 8560226075896518934540) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3244337) (lf 8781713137456840015942) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 15973343398) (lf 1117002670025932840) (lf 15973343398) (lf 15973343398)) (node (lf 6241869851) (lf 1112518862949941308) (lf 6241869851) (lf 6241869851)) (node (lf 16443547861) (lf 1071984262045827086) (lf 16443547861) (lf 16443547861))) (node (node (lf 221203) (lf 131956428857440) (lf 221203) (lf 221203)) (node (lf 33539064422427) (lf 1135039059170656302) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321745) (lf 846751500762988552) (lf 6510321745) (lf 6510321745)) (node (lf 9445872513900345131196) (lf 7674692301558441803812) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 120958896808076) (lf 16107765912) (lf 120958896808076) (lf 120958896808076)) (node (lf 8657575997) (lf 806221308240166920) (lf 8657575997) (lf 8657575997)) (node (lf 9076870068535266394310) (lf 936825693675831308) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178765) (lf 1071986461069115434) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 1117024659453181980) (lf 1384489) (lf 1384489)) (node (lf 7449731087) (lf 130849266098190) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538450182222) (lf 8781713105571002810380) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3440955) (lf 8560289170271767347292) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 1482931) (lf 9371729710346070769708) (lf 1482931) (lf 1482931)) (node (lf 1810525) (lf 1062958371697426502) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 990876586591207450) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429659287) (lf 954848893110747164) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 1080981570796044346) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668572) (lf 8781343808202534502408) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099734106334) (lf 8707800041680603316260) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4362330141) (lf 131956831617126) (lf 4362330141) (lf 4362330141)) (node (lf 125358554284164) (lf 98415686041612) (lf 125358554284164) (lf 125358554284164)) (node (lf 132506789404841) (lf 7305649320498383061004) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293461) (lf 8191345264005464424508) (lf 3293461) (lf 3293461))) (node (node (lf 1044936279962452104) (lf 1026930676807270430) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 132506252353743) (lf 1062947928685772826) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762097385646) (lf 891802890870751246) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3162443))) (node (node (node (lf 13490266249) (lf 109961632899100) (lf 13490266249) (lf 13490266249)) (node (lf 1564857) (lf 9150593961442522431532) (lf 1564857) (lf 1564857)) (node (lf 139103053717661) (lf 1071971072536854608) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599003) (lf 8560181047596826542106) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957989897410068490) (lf 1026913084218572840) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139100906021021) (lf 1144046259633373248) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930430971941) (lf 7305757404690416893960) (lf 59930430971941) (lf 59930430971941)) (node (lf 14167680482238421270592) (lf 891816085010481194) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1017911383462019235) (lf 8486258964412544385052) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 128107132035271) (lf 1112519959240359948) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960491) (lf 1152998479011069964) (lf 7449960491) (lf 7449960491)) (node (lf 3195173) (lf 8191291226307494019142) (lf 3195173) (lf 3195173))) (node (node (lf 59927477723179) (lf 7084333443002902364200) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241820755) (lf 1062947929356861476) (lf 6241820755) (lf 6241820755)) (node (lf 1153054011597586640) (lf 140746078633998) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3178845))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 286725) (lf 286725)) (node (lf 4094009357) (lf 1080959579355201576) (lf 4094009357) (lf 4094009357)) (node (lf 14832804051) (lf 103358119960618) (lf 14832804051) (lf 14832804051)) (node (lf 2056437) (lf 1044938474622779406) (lf 2056437) (lf 2056437))) (node (node (lf 352267) (lf 774711504212951080) (lf 352267) (lf 352267)) (node (lf 1466535) (lf 6862999539014284247086) (lf 1466535) (lf 1466535)) (node (lf 1135030266232471708) (lf 1062970470351863900) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16846250171) (lf 8191291202118238208026) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618172539877081226) (lf 109962706747436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472861) (lf 1035945575461994582) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 8707709954294892953608) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358904033) (lf 1062952873400696874) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88255274378863047984037892) (lf 6420241642551826022428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012041) (lf 90167939727374) (lf 15638012041) (lf 15638012041)) (node (lf 16846266603) (lf 8781496932788888633356) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 8191345269503022563398) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 8265006128515753967656) (lf 3154468903) (lf 3154468903)) (node (lf 8120885333) (lf 140749501890602) (lf 8120885333) (lf 8120885333)) (node (lf 8121131061) (lf 1153035862406725646) (lf 8121131061) (lf 8121131061))) (node (node (lf 9961593105864873598986) (lf 1008911878976176192) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12953526453) (lf 1035937877135769646) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 630578715562180616) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 9445804907121590779930) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4093878285) (lf 864793393237590074) (lf 4093878285) (lf 4093878285)) (node (lf 17114341567) (lf 1080987070233313366) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365607) (lf 8781650052977196253192) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195139) (lf 999920069864292394) (lf 3195139) (lf 3195139))) (node (node (lf 3154452519) (lf 9298023790048298139676) (lf 3154452519) (lf 3154452519)) (node (lf 128657491869834) (lf 120952453488654) (lf 128657491869834) (lf 128657491869834)) (node (lf 139104396091621) (lf 8560280119092047478796) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391797) (lf 8707854109065387671632) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (node (lf 4362461225) (lf 1080989266169593896) (lf 4362461225) (lf 4362461225)) (node (lf 8255135771) (lf 1153024867290767420) (lf 8255135771) (lf 8255135771)) (node (lf 974951) (lf 738675004102967322) (lf 974951) (lf 974951))) (node (node (lf 1243022086335774724) (lf 136355549110392) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 105016045559963) (lf 9298023803242437673012) (lf 105016045559963) (lf 105016045559963)) (node (lf 8657838173) (lf 1044909887320080392) (lf 8657838173) (lf 8657838173)) (node (lf 2089087) (lf 8781496945983028166692) (lf 2089087) (lf 2089087))) (node (node (lf 6375596059) (lf 1008922874964869204) (lf 6375596059) (lf 6375596059)) (node (lf 140750441922748) (lf 806234502379896840) (lf 140750441922748) (lf 140750441922748)) (node (lf 66527500755045) (lf 1071933684510212108) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326221) (lf 8191246184813662093372) (lf 3326221) (lf 3326221))) (node (node (lf 57727112224777) (lf 9150341752166807830558) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 806234503587856410) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090855) (lf 846761396367736846) (lf 132507192090855) (lf 132507192090855)) (node (lf 3277117) (lf 8781695135152958406748) (lf 3277117) (lf 3277117)))) (node (node (node (lf 145136138895364) (lf 3408255) (lf 145136138895364) (lf 145136138895364)) (node (lf 4094074917) (lf 9297996777246626889772) (lf 4094074917) (lf 4094074917)) (node (lf 12839366271999406669852) (lf 1153057307581481030) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056315) (lf 1153006175592464410) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 1144000077460652060) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810925) (lf 131954818678848) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 8191093033839028895752) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 8707854084876131860516) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 158336117096476) (lf 6641539521041959993372) (lf 158336117096476) (lf 158336117096476)) (node (lf 12027736546106338197510) (lf 98415686270988) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899561) (lf 8707601870102859120652) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277083) (lf 8560289152679581302844) (lf 3277083) (lf 3277083))) (node (node (lf 90068884532267570048622602) (lf 6641602578033813061672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16174948553) (lf 90167939776548) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363561) (lf 1062939679260966926) (lf 141303419363561) (lf 141303419363561)) (lf 3342667)))) (node (node (node (node (lf 548871) (lf 3277151) (lf 548871) (lf 548871)) (node (lf 59927477723173) (lf 6862999535715749363752) (lf 59927477723173) (lf 59927477723173)) (node (lf 6376054867) (lf 114361222430762) (lf 6376054867) (lf 6376054867)) (node (lf 2056439) (lf 936857579513495566) (lf 2056439) (lf 2056439))) (node (node (lf 1206980094170578948) (lf 109962438205480) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 2023615) (lf 9297969756748374245422) (lf 2023615) (lf 2023615)) (node (lf 105784551419033653416149022) (lf 1112518865231642718) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727732019293) (lf 9445669799132769419290) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 4093878299) (lf 131952939302956) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401697964) (lf 1035951073020133472) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16443580645) (lf 8191246156226359771144) (lf 16443580645) (lf 16443580645)) (node (lf 141304224751809) (lf 990900775847247914) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 125905692565667) (lf 7084333436405832597532) (lf 125905692565667) (lf 125905692565667)) (node (lf 745551) (lf 103358119960590) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 8191246158425383026700) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 9445723866517553774662) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 3154436111) (lf 9298023796645367906344) (lf 3154436111) (lf 3154436111)) (node (lf 189124053745748) (lf 1112503469786923068) (lf 189124053745748) (lf 189124053745748)) (node (lf 16980582645) (lf 1071977664975962126) (lf 16980582645) (lf 16980582645))) (node (node (lf 13959790728) (lf 1144019867797536832) (lf 13959790728) (lf 13959790728)) (node (lf 12953526441) (lf 8265105211006091182126) (lf 12953526441) (lf 12953526441)) (node (lf 6510338141) (lf 7674476113383164837896) (lf 6510338141) (lf 6510338141)) (node (lf 141304224653501) (lf 990882084149346340) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386186381) (lf 1008911879848591424) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819226783) (lf 1080990369707769956) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563297027211302) (lf 9445795890026731372552) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3383707) (lf 1153042459476590634) (lf 3383707) (lf 3383707))) (node (node (lf 11342766243) (lf 131954818383900) (lf 11342766243) (lf 11342766243)) (node (lf 7449747535) (lf 135804584968206) (lf 7449747535) (lf 7449747535)) (node (lf 1135039063399416036) (lf 8560289126291302236172) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 8707863116264642429008) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 167128854790184) (lf 9372062974519473537064) (lf 167128854790184) (lf 167128854790184)) (node (lf 14832853147) (lf 990900775847247923) (lf 14832853147) (lf 14832853147)) (node (lf 2023655) (lf 8117306067439661121562) (lf 2023655) (lf 2023655))) (node (node (lf 10182981059645553131524) (lf 711654513232298012) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1126003273486450842) (lf 1080987067951611956) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8657838161) (lf 6051225685288554807304) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634616894) (lf 8191246171619522560036) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6375858207) (lf 1117010365533585494) (lf 6375858207) (lf 6375858207)) (node (lf 680003) (lf 936847137911209992) (lf 680003) (lf 680003)) (node (lf 1621353597059760168) (lf 8117261023746805940236) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3260687) (lf 9445624781828193304636) (lf 3260687) (lf 3260687))) (node (node (lf 92919941079177) (lf 7895981169550786134046) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 846775146571595802) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 999883785980035086) (lf 140203907735759) (lf 140203907735759)) (node (lf 3547567) (lf 8707908159957497610334) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10268778631) (lf 85772108062748) (lf 10268778631) (lf 10268778631)) (node (lf 1098981675520925874) (lf 9298023798844391161900) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 123709890978005) (lf 999913474472263760) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615675) (lf 8560136011600552755226) (lf 8389615675) (lf 8389615675))) (node (node (lf 101165338640520) (lf 109961767223326) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115557187765) (lf 1080987068756918336) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 846751500763217928) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808577) (lf 8781650068370359042084) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 158336117375004) (lf 6346436651858344083484) (lf 158336117375004) (lf 158336117375004)) (node (lf 963883583378350214) (lf 936847138179645452) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 136904835670185) (lf 891789696731267084) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178785) (lf 8707908141265799938108) (lf 3178785) (lf 3178785))) (node (node (lf 4094009387) (lf 8264916056523206393896) (lf 4094009387) (lf 4094009387)) (node (lf 14430150867) (lf 1112503468176310308) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856721) (lf 108856349114382) (lf 132507057856721) (lf 132507057856721)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 9297969753449839362088) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839052823) (lf 127555362160682) (lf 5839052823) (lf 5839052823)) (node (lf 2056419) (lf 1062958370958917646) (lf 2056419) (lf 2056419))) (node (node (lf 10537246853) (lf 131952939196460) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361316282518) (lf 900825490267832366) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 1071984266676387944) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889492541) (lf 8781641055673546145818) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6241361947) (lf 810743600639279150) (lf 6241361947) (lf 6241361947)) (node (lf 8523358271) (lf 1035953272043389028) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 8707800026287440527368) (lf 16443547813) (lf 16443547813)) (node (lf 141303419248833) (lf 1071965570347876394) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 125906229469349) (lf 7084360458003596869660) (lf 125906229469349) (lf 125906229469349)) (node (lf 876635) (lf 108856349188110) (lf 876635) (lf 876635)) (node (lf 1639370194860933164) (lf 9445624755439914237964) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3522863) (lf 9445732873716808532038) (lf 3522863) (lf 3522863)))) (node (node (node (lf 106501) (lf 3244399) (lf 106501) (lf 106501)) (node (lf 91277957943849737030778894) (lf 1026930677478359080) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6376104027) (lf 1112511166368432188) (lf 6376104027) (lf 6376104027)) (node (lf 16980549861) (lf 1071978764487606286) (lf 16980549861) (lf 16980549861))) (node (node (lf 13959790728) (lf 136352864755832) (lf 13959790728) (lf 13959790728)) (node (lf 16711622825) (lf 9150620984139798331438) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329681) (lf 693629111150690312) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104664395965) (lf 1071946878649974820) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103364630364300) (lf 117661167190102) (lf 103364630364300) (lf 103364630364300)) (node (lf 532543) (lf 1144050660901109880) (lf 532543) (lf 532543)) (node (lf 131407143526599) (lf 76968632631308) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260681) (lf 1062977062656868394) (lf 3260681) (lf 3260681))) (node (node (lf 15503515811) (lf 1080987066340999196) (lf 15503515811) (lf 15503515811)) (node (lf 5302181903) (lf 135805256138766) (lf 5302181903) (lf 5302181903)) (node (lf 1135039063399366828) (lf 8707908114877520871436) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3309881) (lf 8781695128555888640080) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 483379) (lf 8264925065921484406828) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 1044943977214443590) (lf 14698569883) (lf 14698569883)) (node (lf 8658034793) (lf 846761396367867930) (lf 8658034793) (lf 8658034793))) (node (node (lf 10268893331) (lf 810733705034629148) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026781) (lf 9150449853951027707962) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474257) (lf 8191047997842755108872) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358756543) (lf 8117504231320823922724) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122056462254230) (lf 1135030261601239136) (lf 122056462254230) (lf 122056462254230)) (node (lf 15302557896) (lf 1071931485487259656) (lf 15302557896) (lf 15302557896)) (node (lf 128108608659625) (lf 9445426597056309575692) (lf 128108608659625) (lf 128108608659625)) (node (lf 3195157) (lf 8707800054874742849596) (lf 3195157) (lf 3195157))) (node (node (lf 1044936279962468516) (lf 8265006123018195828766) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 184724396580942) (lf 1112510064575086618) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762366017710) (lf 1153006175592333326) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3260743) (lf 8781713156148537688168) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490004101) (lf 13423018051) (lf 13490004101) (lf 13490004101)) (node (lf 516135) (lf 1117002670294368300) (lf 516135) (lf 516135)) (node (lf 139103053766813) (lf 1062963873282097232) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255266875) (lf 7674737332057157451802) (lf 8255266875) (lf 8255266875))) (node (node (lf 85232590831888008332066826) (lf 864783497632940072) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139100906021045) (lf 9371981922920320254016) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430972003) (lf 999873890375516168) (lf 59930430972003) (lf 59930430972003)) (node (lf 70926889394241) (lf 9445777891021384646692) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 2886000675) (lf 900812294920142876) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 1062947927746248716) (lf 14027399367) (lf 14027399367)) (node (lf 7315742819) (lf 1044912086343565324) (lf 7315742819) (lf 7315742819)) (node (lf 3293473) (lf 9445795918614033694780) (lf 3293473) (lf 3293473))) (node (node (lf 24741897609229) (lf 9297933724652820332584) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 1044933530847346724) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 127550328487950) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 129753983254668) (lf 9297996775047603634216) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951382) (lf 130849266098218) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859763) (lf 999913472794427406) (lf 1859763) (lf 1859763))) (node (node (lf 43433863667727) (lf 864786795295408174) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362543145) (lf 1080969475362652206) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194654) (lf 1112519965682810988) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658419772) (lf 8781650062872800903194) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 761885) (lf 131953073520686) (lf 761885) (lf 761885)) (node (lf 8523341871) (lf 1117019164847833190) (lf 8523341871) (lf 8523341871)) (node (lf 57731273482311) (lf 8707854069482969071624) (lf 57731273482311) (lf 57731273482311)) (node (lf 9482770506746634698944) (lf 1044949469739221034) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 8412490009117514285188) (lf 7084387479601361141788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695883) (lf 114354578415630) (lf 1695883) (lf 1695883)) (node (lf 132507057873125) (lf 8707800028486463782924) (lf 132507057873125) (lf 132507057873125)) (node (lf 3260721) (lf 9445795924111591833670) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 15973466287) (lf 8265105207707556298792) (lf 15973466287) (lf 15973466287)) (node (lf 6376087635) (lf 1071960072789655603) (lf 6376087635) (lf 6376087635)) (node (lf 16443547829) (lf 1153049056546455566) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111059) (lf 131956428505155) (lf 10403111059) (lf 10403111059)) (node (lf 67624059232299) (lf 9298276001523035996206) (lf 67624059232299) (lf 67624059232299)) (node (lf 8657838173) (lf 891787497707782152) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345000124) (lf 8117414159328276348964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 136352864862328) (lf 1302559) (lf 1302559)) (node (lf 532537) (lf 98415417606152) (lf 532537) (lf 532537)) (node (lf 9076870068535266394278) (lf 990868890009583628) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195149) (lf 1153051255569743914) (lf 3195149) (lf 3195149))) (node (node (lf 2751782949) (lf 1135039057962696732) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929432590) (lf 130853897093134) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503516619794991923246) (lf 9445795892225754628108) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3522875) (lf 8707863122861712195676) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 1532083) (lf 6862999537914772619308) (lf 1532083) (lf 1532083)) (node (lf 68725718605909) (lf 1112518863621029958) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 999883785980166170) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671546515) (lf 963856092365504540) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860061) (lf 1080987068354265146) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 738665108498317320) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099734106302) (lf 8781587017975575740452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6509813789) (lf 136355549216888) (lf 6509813789) (lf 6509813789)) (node (lf 15302557828) (lf 135799081385996) (lf 15302557828) (lf 15302557828)) (node (lf 136904835915977) (lf 7674584201973245181964) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326229) (lf 8560280145480326545468) (lf 3326229) (lf 3326229))) (node (node (lf 32438747504683) (lf 131954818400286) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101206735) (lf 1071941381091909658) (lf 15101206735) (lf 15101206735)) (node (lf 9372022478413690945710) (lf 936838887815544846) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3195211))) (node (node (node (lf 7379454317793297612932) (lf 1116978478823964700) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515687) (lf 9371954890327439704108) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520916) (lf 1112519963803762768) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598971) (lf 8707755000186771390490) (lf 16980598971) (lf 16980598971))) (node (node (lf 6862900449933387776138) (lf 131952670867496) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 9298276011418640646208) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745918501) (lf 7674692286165279014920) (lf 64328745918501) (lf 64328745918501)) (node (lf 14167680482238152835136) (lf 936852081955274794) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 1351717) (lf 1080956280014962716) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 1153019920293822476) (lf 114912455614601) (lf 114912455614601)) (node (lf 8255266859) (lf 7305757406889440149516) (lf 8255266859) (lf 8255266859)) (node (lf 3227941) (lf 8560226107782356140102) (lf 3227941) (lf 3227941))) (node (node (lf 59926403964941) (lf 900815594260381736) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820755) (lf 1112518861339328548) (lf 6241820755) (lf 6241820755)) (node (lf 811091) (lf 891816085010481166) (lf 811091) (lf 811091)) (lf 3195229))))) (node (node (node (node (node (lf 90119) (lf 3162463) (lf 90119) (lf 90119)) (node (lf 7315365933) (lf 9150368779262130241576) (lf 7315365933) (lf 7315365933)) (node (lf 16443482325) (lf 103366105989162) (lf 16443482325) (lf 16443482325)) (node (lf 2007267) (lf 1062952873400696846) (lf 2007267) (lf 2007267))) (node (node (lf 1155211) (lf 783718703467708456) (lf 1155211) (lf 1155211)) (node (lf 1466519) (lf 7084360467899201519662) (lf 1466519) (lf 1466519)) (node (lf 1826911) (lf 1071977664975962163) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 8560226083593100328986) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 954857689203769388) (lf 1286173) (lf 1286173)) (node (lf 103915996946589) (lf 131955758268502) (lf 103915996946589) (lf 103915996946589)) (node (lf 15369789605) (lf 8781496930589865377800) (lf 15369789605) (lf 15369789605)) (node (lf 141304358904001) (lf 1071960072789655594) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88255274414894044026257412) (lf 7084324429206577840156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035209) (lf 135800692178958) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943843) (lf 9445579719443640451084) (lf 16040943843) (lf 16040943843)) (node (lf 3457321) (lf 8560280150977884684358) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 8412580081105698816040) (lf 4228243499) (lf 4228243499)) (node (lf 8120967255) (lf 891816092325429308) (lf 8120967255) (lf 8120967255)) (node (lf 8389566565) (lf 999920069864292366) (lf 8389566565) (lf 8389566565))) (node (node (lf 81605370723245044522893318) (lf 131954281373760) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416622761) (lf 131954818531374) (lf 12416622761) (lf 12416622761)) (node (lf 6510338141) (lf 6051162634893771505672) (lf 6510338141) (lf 6510338141)) (node (lf 139105067049149) (lf 846766893926006820) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6241361933) (lf 1008908581313708090) (lf 6241361933) (lf 6241361933)) (node (lf 12819325103) (lf 1117024664016584800) (lf 12819325103) (lf 12819325103)) (node (lf 61029808136231) (lf 8707908112678497615880) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227907) (lf 1044956066809085994) (lf 3227907) (lf 3227907))) (node (node (lf 6912548903) (lf 963880281889751068) (lf 6912548903) (lf 6912548903)) (node (lf 1695823) (lf 120958292295694) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 8707854071681992327180) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424565) (lf 8781641085360360095824) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 4362444841) (lf 1080990365681238056) (lf 4362444841) (lf 4362444841)) (node (lf 14967087323) (lf 1153057306910392380) (lf 14967087323) (lf 14967087323)) (node (lf 974935) (lf 6936714446720102334490) (lf 974935) (lf 974935))) (node (node (lf 1243039678521819140) (lf 138554572365948) (lf 1243039678521819140) (lf 1243039678521819140)) (node (lf 138001394393243) (lf 9371810779537410097204) (lf 138001394393243) (lf 138001394393243)) (node (lf 8657838161) (lf 1062924286097997832) (lf 8657838161) (lf 8657838161)) (node (lf 70927023726687) (lf 9445579732637779984420) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 2080563215) (lf 131955623657556) (lf 2080563215) (lf 2080563215)) (node (lf 140750441922744) (lf 98415417835528) (lf 140750441922744) (lf 140750441922744)) (node (lf 57731273498665) (lf 1152998479010840588) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162383) (lf 8560181066288524214332) (lf 3162383) (lf 3162383))) (node (node (lf 7046897705) (lf 6420241643651337650206) (lf 7046897705) (lf 7046897705)) (node (lf 16040714439) (lf 1112479278249050138) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 891797393312530446) (lf 140203907735787) (lf 140203907735787)) (node (lf 3309885) (lf 9445777921807710224476) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1188972292462395396) (lf 3441023) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93091568025198314593337380) (lf 900825490133614636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12839492374438441861148) (lf 990906279244038224) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523849851) (lf 7305757414586021543962) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268885128) (lf 774706007527227422) (lf 10268885128) (lf 10268885128)) (node (lf 95507501207548606221221916) (lf 1117002671636545600) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772459235) (lf 8560027915313891016712) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841377) (lf 8781641061171104284708) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1297089473536049180) (lf 900806797361922076) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 127008023060679) (lf 135799081615372) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 8781388846397831544844) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293467) (lf 8707863105269526151228) (lf 3293467) (lf 3293467))) (node (node (lf 90068884532266470469812234) (lf 6862963506918730334248) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16175079633) (lf 135800692228132) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074449) (lf 1071946878649925646) (lf 132507192074449) (lf 132507192074449)) (lf 3440975)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 59926403915789) (lf 7084360464600666636328) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839151175) (lf 135803645329450) (lf 5839151175) (lf 5839151175)) (node (lf 2023651) (lf 990900775847247886) (lf 2023651) (lf 2023651))) (node (node (lf 1206988890263601156) (lf 783720902490964012) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1368215) (lf 7084387489496965791790) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664121374) (lf 1071978769118249054) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727732019261) (lf 8191345245313766752282) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6241361947) (lf 1116987275789402156) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401697948) (lf 131956429357152) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15638241445) (lf 8560181037701221892104) (lf 15638241445) (lf 15638241445)) (node (lf 141304224686305) (lf 999907975236206634) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 99517413531813) (lf 900815593455075356) (lf 99517413531813) (lf 99517413531813)) (node (lf 876623) (lf 103366105989134) (lf 876623) (lf 876623)) (node (lf 68726792478765) (lf 8560181039900245147660) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244331) (lf 8560289158177139441734) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 4228243471) (lf 9371810772940340330536) (lf 4228243471) (lf 4228243471)) (node (lf 189124053827670) (lf 999902477677985843) (lf 189124053827670) (lf 189124053827670)) (node (lf 16712114405) (lf 1153042459476590606) (lf 16712114405) (lf 16712114405))) (node (node (lf 13959790728) (lf 123158725222496) (lf 13959790728) (lf 13959790728)) (node (lf 12953526425) (lf 1080981569990737966) (lf 12953526425) (lf 12953526425)) (node (lf 6510338129) (lf 8117197971152999383048) (lf 6510338129) (lf 6510338129)) (node (lf 141304224522429) (lf 999889283538305060) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230797) (lf 131954281480256) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325167) (lf 1117024664285020260) (lf 17114325167) (lf 17114325167)) (node (lf 128108608643271) (lf 9445804897225986129928) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178761) (lf 1044957166320730154) (lf 3178761) (lf 3178761))) (node (node (lf 11745435815) (lf 1117002669220626460) (lf 11745435815) (lf 11745435815)) (node (lf 5436465167) (lf 127550328561678) (lf 5436465167) (lf 5436465167)) (node (lf 1080994218402152620) (lf 8707863078881247084556) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3408183) (lf 8781650092559614853200) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 167130062766124) (lf 9372080988917983051816) (lf 167130062766124) (lf 167130062766124)) (node (lf 14967070931) (lf 990900781685899334) (lf 14967070931) (lf 14967070931)) (node (lf 2023639) (lf 8191093043734633545754) (lf 2023639) (lf 2023639))) (node (node (lf 1243039680132513796) (lf 756690509506084892) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 1126004372998078618) (lf 9298167918430513791028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212113) (lf 693629112224530440) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358985967) (lf 8560181053094384680996) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 52228882915343) (lf 1144031963297857622) (lf 52228882915343) (lf 52228882915343)) (node (lf 811075) (lf 1044933528968298504) (lf 811075) (lf 811075)) (node (lf 1621361843598295080) (lf 8191048000041778364428) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3293455) (lf 8117504244514963456060) (lf 3293455) (lf 3293455))) (node (node (lf 101716168319113) (lf 1080958479172468766) (lf 101716168319113) (lf 101716168319113)) (node (lf 184724396580942) (lf 936847139119169562) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507191861423) (lf 1044919782924828686) (lf 132507191861423) (lf 132507191861423)) (node (lf 3162439) (lf 8781695136252470034526) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11342520455) (lf 86871620280350) (lf 11342520455) (lf 11342520455)) (node (lf 1098979476296319140) (lf 963880282963492908) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218715) (lf 1112511167710609488) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523833451) (lf 8707709964190497603610) (lf 8523833451) (lf 8523833451))) (node (node (lf 12349284488) (lf 1008893188150919198) (lf 12349284488) (lf 12349284488)) (node (lf 106115557187757) (lf 9150593972437638709312) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772442787) (lf 891787497708011528) (lf 15772442787) (lf 15772442787)) (node (lf 70927023611969) (lf 9445732855025110859812) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1335331) (lf 6641584557038233780252) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278150) (lf 999897532962947084) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9150666052579047833768) (lf 936825693676060684) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211553) (lf 8781695117560772362300) (lf 3211553) (lf 3211553))) (node (node (lf 3020251149) (lf 8412490009113151242280) (lf 3020251149) (lf 3020251149)) (node (lf 14698586323) (lf 990890335318802468) (lf 14698586323) (lf 14698586323)) (node (lf 141303419347153) (lf 114354578341902) (lf 141303419347153) (lf 141303419347153)) (lf 3260753)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 130304812884109) (lf 7084387486198430908456) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038389123694614) (lf 135805256138794) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056403) (lf 1071965570347876366) (lf 2056403) (lf 2056403))) (node (node (lf 11610988677) (lf 1116987274916986924) (lf 11610988677) (lf 11610988677)) (node (lf 4362543157) (lf 8265006131814288850990) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862815) (lf 1153049059969204328) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889361469) (lf 9445723842328297963546) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51129237069837) (lf 864786796167823406) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 131956697792612) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229092) (lf 8781587002582412951560) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9482770506747171700960) (lf 1153030364848504874) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 125905424130181) (lf 900818891990007836) (lf 125905424130181) (lf 125905424130181)) (node (lf 12175328519692063621130) (lf 108863664209934) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1639378441399517228) (lf 8117504218126684389388) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3178801) (lf 8707908146763358076998) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 12752117926) (lf 1035937876733116456) (lf 12752117926) (lf 12752117926)) (node (lf 6241869907) (lf 1044938479656304700) (lf 6241869907) (lf 6241869907)) (node (lf 16980549845) (lf 1153043558988234766) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 131955757334539) (lf 1204243) (lf 1204243)) (node (lf 16711622809) (lf 9298194936729743179822) (lf 16711622809) (lf 16711622809)) (node (lf 6510338129) (lf 738665108095483912) (lf 6510338129) (lf 6510338129)) (node (lf 139104127525053) (lf 1153011673150603300) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 120956816408716) (lf 123158725328992) (lf 120956816408716) (lf 120956816408716)) (node (lf 532541) (lf 1144052859924365436) (lf 532541) (lf 532541)) (node (lf 127008828350631) (lf 846753699786244108) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293449) (lf 1071984262045827114) (lf 3293449) (lf 3293449))) (node (node (lf 15503581351) (lf 8486529180390187106332) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 129754385448974) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 8781695091172493295628) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 8781713142954398154832) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 417827) (lf 8486285994806401679404) (lf 417827) (lf 417827)) (node (lf 16846119067) (lf 1062958370958917683) (lf 16846119067) (lf 16846119067)) (node (lf 8121032761) (lf 891797393312661530) (lf 8121032761) (lf 8121032761))) (node (node (lf 10671562903) (lf 864776900563173404) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311931) (lf 9298023806540972556346) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942032) (lf 8559982879317617229832) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140204578824415) (lf 8191291207615796346916) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122058542669978) (lf 1144037460855996512) (lf 122058542669978) (lf 122058542669978)) (node (lf 14228717700) (lf 1071955126732570632) (lf 14228717700) (lf 14228717700)) (node (lf 136905372803303) (lf 738667307521572876) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227925) (lf 8781587031169715273788) (lf 3227925) (lf 3227925))) (node (node (lf 1044928033423917192) (lf 1080969474288910366) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 184724396580942) (lf 1044933530176258074) (lf 184724396580942) (lf 184724396580942)) (node (lf 8855513644349823500462) (lf 90162772344846) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293511) (lf 9445804952201567518828) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342651529) (lf 123155503997024) (lf 11342651529) (lf 11342651529)) (node (lf 93696104730989123072213014) (lf 8265105209906579554348) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 1112518864292118608) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114833147) (lf 8117459189826991996954) (lf 17114833147) (lf 17114833147))) (node (node (lf 85232590957989897477251082) (lf 109962438311976) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916399599773) (lf 1117024661869101120) (lf 103916399599773) (lf 103916399599773)) (node (lf 59930162520101) (lf 1044909887320309768) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926620958785) (lf 8781713118765142343716) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11208532131) (lf 8264898035527627112476) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 1071933684510515212) (lf 15638012103) (lf 15638012103)) (node (lf 8255283307) (lf 1062926485121482764) (lf 8255283307) (lf 8255283307)) (node (lf 3326241) (lf 9445804925813288452156) (lf 3326241) (lf 3326241))) (node (node (lf 59926403964965) (lf 9371720700947792756776) (lf 59926403964965) (lf 59926403964965)) (node (lf 981902380739747986) (lf 1044925281490239524) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153054011731837136) (lf 129749620178958) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3227993)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 129754989961356) (lf 9371783751342576058408) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108003719927611542) (lf 130853897093162) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1728691) (lf 1044949469739221006) (lf 1728691) (lf 1728691))) (node (node (lf 9961448981879698046982) (lf 109962840858670) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8120705081) (lf 9298023799943902789678) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161129118) (lf 1153051258992459884) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658288700) (lf 9445732849527552720922) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878285) (lf 1135002773810544686) (lf 4093878285) (lf 4093878285)) (node (lf 12953575611) (lf 136355549610104) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 8781641045777941495816) (lf 61029942616135) (lf 61029942616135)) (node (lf 9482770504547611443392) (lf 1062963868517138474) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 8412526037914533249156) (lf 900825489059872796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925339) (lf 114361222430734) (lf 1925339) (lf 1925339)) (node (lf 139104127639781) (lf 8781587004781436207116) (lf 139104127639781) (lf 139104127639781)) (node (lf 3309873) (lf 9445804931310846591046) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (node (lf 130854635823270) (lf 1080981569588084776) (lf 130854635823270) (lf 130854635823270)) (node (lf 8255168603) (lf 1071960077420576828) (lf 8255168603) (lf 8255168603)) (node (lf 16443416757) (lf 1071986461069115406) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161240211) (lf 1117015862219309152) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 8264979113515059462196) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794717) (lf 936823494652575752) (lf 794717) (lf 794717)) (node (lf 9445872513899808129212) (lf 8191201135623248773156) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2080595991) (lf 138551888117884) (lf 2080595991) (lf 2080595991)) (node (lf 1056833) (lf 135798812950536) (lf 1056833) (lf 1056833)) (node (lf 9076843046387410583718) (lf 999876089398542348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244301) (lf 1153052355081388074) (lf 3244301) (lf 3244301))) (node (node (lf 3825541157) (lf 9372062967922403770396) (lf 3825541157) (lf 3825541157)) (node (lf 14027448519) (lf 135805658841102) (lf 14027448519) (lf 14027448519)) (node (lf 13503584176538449985582) (lf 9445804899425009385484) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3178813) (lf 8781650099156684619868) (lf 3178813) (lf 3178813)))) (node (node (node (lf 891803995751907463) (lf 3539325) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1466531) (lf 7084360466799689891884) (lf 1466531) (lf 1466531)) (node (lf 68725987057749) (lf 1071965570347876403) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284664) (lf 1044919782924959770) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 1008892088639291420) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 9298167921729048674362) (lf 68723839311925) (lf 68723839311925)) (node (lf 140752589668560) (lf 6936714436824497684488) (lf 140752589668560) (lf 140752589668560)) (node (lf 9445881521099733975230) (lf 9445669804630327558180) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6510092319) (lf 138554572472444) (lf 6510092319) (lf 6510092319)) (node (lf 1630279) (lf 806229005090111500) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 8117306059743079727116) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162395) (lf 8707854098070271393852) (lf 3162395) (lf 3162395))) (node (node (lf 32438747488291) (lf 1117002669354844190) (lf 32438747488291) (lf 32438747488291)) (node (lf 16174948559) (lf 1071955127940530202) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107241) (lf 990882084149297166) (lf 132507192107241) (lf 132507192107241)) (lf 3244363))) (node (node (node (lf 106507) (lf 783713205909569566) (lf 106507) (lf 106507)) (node (lf 1515671) (lf 9150611975841031946284) (lf 1515671) (lf 1515671)) (node (lf 1008927827197329564) (lf 1153035865829670992) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114816747) (lf 8781541976481743814682) (lf 17114816747) (lf 17114816747))) (node (node (lf 8043492070650799079562) (lf 783720903363379244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 9372062987713613070400) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604255219359170596) (lf 8117414143935113560072) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 141304359002353) (lf 990895278289027114) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 55528894308389) (lf 9150341751067296202780) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 98416625664014) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261609002) (lf 8117414146134136815628) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3260709) (lf 8707800060372300988486) (lf 3260709) (lf 3260709))) (node (node (lf 4094009381) (lf 8264925063722461151272) (lf 4094009381) (lf 4094009381)) (node (lf 761941) (lf 1071946878650048548) (lf 761941) (lf 761941)) (node (lf 811059) (lf 936852081955274766) (lf 811059) (lf 811059)) (lf 3244381))))))
set_option maxRecDepth 524288 in
private def p34459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14005816f02e2114c04f8ed1027a01040808099033206ec031478b866e0e3c3c590f70b2e209c4158855106e1dbc3e282e9057637b40a081628f170e3c127878b21a21e6287cc2bb05d143d608d90e7066e43d442a8799049e0e441c790f70b2e20b44078743012234e41148d6ca1ef38541148f12a1eb0e441c788270e7a165c0488d90a1e71e64878c8550f8143be50e82d31429434642a8f13104e165a3dfc2af06811e2e15d90d105d21e2c42987bea1a30e441c790d0a1db406c41250eb80620192858c209006a42c2874c597104e21543b78162a1cf081c1028d90a1a71f2c3a250c1871e0ebc86690c11c2a37f42cb811b066e209c42a876f027a434a08fc391023d41861c8838d20c1439641b8772a1c71e6412750e18f16214c3cb50df90aa1ff286ec3cd0169434e2648168a1830ebc1d690cd07560e9c1c790c11c2e38547088e191bfa433c2cb8e0f105620dc400838d21a5436e08e8466a1b3193c20f50d78fd6435626483d8a1a7130c86250d185760792867c4470da6134424f50cda1923d24865c1f11df5432610381ed1e25431e31b86baa18b048c23350c38086143c1ac50c1871e43042cb882710aa1fac85f50c1875e385285fc4c707b1047e08f8090a17b200441b87ef07b142ee3a287cb0fe60f6285cc02f011d42de1ec90b584a242ce84887f0a1630e3c84e50af8c9e192c25150ad8c9e192c24c50ab850a187429e50a9805e019a853c4fb1f0d1d9641b8764a14b00fc03e50a380b20de41b750a1846e177284fc1c32049427684b808ea137420c401509984c2097c01550979fca165a811c02f0392408a84ac53106ee0dba849c68b0b2d4246407879ea11f1fcc40283d11f630e342324fa9a11e3ea425784bb1f813ea68478fa9094e3ec2847c4b1098e12f47d0508d804a006c04d508b80fe00d408c808ca11300fc1ac508789860f62842c03501263f942ca5083901e20b2250c2b301d912762508399093942061cd839f093541fe2e685c7074941f606f841ca073192c19590388dbf192c36f507b85f219f435d42b5856a076283cc25b055209b2463c8c7118922fe0b88fe29153019437ac74710a61cba0abc8a902ae1bd445f50778e7a215439880648fcb1f941cb507587a21d143e587f28cbf192432f506f90921cca828c2af20dd21de1d0839d093e21dc24c4861a0a22182839c74920db215441350038c92400a826c0d720da03a243bc0890646038c0a9487190ee4134438507181ae03a2837c347051603a2827c321209d0b0612a82c0a0db0224835c27f04f6054a834c0d702a6419e13d80e890c7218c43048a982ae22a2832c441029e03d2831c28b068d418605d80f4a0bf03d47f5873aa0bb038c82dc3ed083d41663e988490e951e9e42787a68f6f218c3db504d82be21ba465c32d046d226644c88910dda225a460c1b30a7d22ee31a85a50d710cbe19785d6914f22ec46286f7114d22b604388c0914b232c45288ac8f570cac826472b8e561eaa82bc64b0cee1b6a82ac479026d414e12d82ff054a18e4136505190c6212a463c8c70de6229a3c3c83d0f0d413e1a3827d046d413604488c384ba1a0c16748ad915a1bdc461504b9d8208146b1427184b609c2452c6eb0dda2292824c3e50bf5411e33b86baa08b096c152826c918316a410f48ab8b4e067a378c7a51099055e0ab88c10de622920abc6f10dee22aa0aac1550516055a821c16520831cf481fc8550edd40f631c86bc907f192431982ab0cb91cb6396883f0c0140ee272853e8f4b216c3d250398d061b7a137c25b04dd232633682bf84aa0afa37ac6f5119108f633b86dc847708ec144823c920f243c21489068eb320dc3ac46c3889a03fa135c25b04d51afe36186050d7d40de4b98a0f05b2285a81ac25d0cfa0b32819c64f01b60fb420e50318c9218bc4a442c984ba0b2253ec64914f9409e31b86c09667192481343498c9a06d4276853c81df181430b840881cf03bc13f80e6868b0d2413d834494fb0ad4318866094d72bdc59986e91669208653586ed14f91c2638483250dbd1ca63948820a05f0a241a146638562198a816c04306b140ae32482b50cc5232e46588bf0dde22a22a0c54105161b8240ec82710aa20724a6c6d309a617641cf84988a83192c20e86170db5076e0d9854083af075c13e81da92930ad43304943928625244a6842312a540a615b8662a04f0adc33049439286252c21289449287109c2148942916718bc32d488d911a15244595025806e0804811c08f2043093480fc73d10aa1e6280ec08503c5406e429878aa0331d0480bc8371001405601981c500cd1e4639487908f03203c3c05013889e1882808c5e30b0216ba807c8550f19403611880a2a017028c7f3cfe70f19402622983a49fc700dc7f1808f80fe023a803c04d00cd40162bd822b03c5400e316865e814702040515001856607527ffc2af068d3ff642d88408f9f214c3e74ffb8ef63fe642a87309fef15e42ca47ad84ee1e8c43187ac9feb1e2c429873a9fe7014c0514ff1810a028c1c781e29fdf1cec7f6c8530e8d3fae429875e9fd31d847f3c8550e913f96416880f0e853f8e0c2873f0efb21243be462989f6165222fc45f0c521a7a0cbc18b032e00aa7f0c2af01d13f7e15780ec96632cc42a38a489fbb06cc29e4fdb81b610727ecc4e30a51) (ReplayFast.packedGroup 6 0xfb431047c5800a01923e0c4f30a9d1e7e0e49006823f238404c890c8097012c1d4811f076a37fa3afc8410c01047e02583b507620ea408f8e1c8723143c0cf411f80960ed41d48e21023e012c1da83a9071e081c19b8391027a386c34d812321d10e4619b820707660ed41d483a7071e0e3408d8e1b1c461a6c2cb882b106e1f1440082e908ce12942628e250da6127c229875e82cf3a3415d8f22823f047c1c884df0096059c1da83a91c41059e025811f01620e4419b8447076a0ea41c782071c4a1a542cb88271056215441b876f0f8a046c3cf813d094a059a3cfc11b010e1e7c174475f8f8237221c8c04b023e13441d883a9076a387208fc04b076a0ea41c78391068a047c7108e25040e0cdc34a8597105620dc3e2811b07620ea41da8e1d088e0ecc7118b9f1746021c1d382e9057220b43af8dc8905b0ea41da87c1857637ba3cfc2b91bde0aec6e4812f02011d7e09789a5020611fc1d280bf0c6e434208fc3b507520e3c69d8e211c4a082434a9097023d1d1e413885521c50e4602583b50752388402583b3076a0ec41d483a7071e081c1c88597104a20ac42988370ebe1f143a3808717462e7c70e8e23088e433c19b813d023641841748dc9057204bc0818481017e1aa486d4747871e081c1c88597105a203c3a1804b076a0ea408f8d3a8723012c1d983b507620ea41d3868b07211c5e279859487232e8c70e8e23088e1f02035c8370e69012e3a3806b1e92012c34583a707223d0c3498f4d1bfa0eec1dc8f4b0e2e3d123c6c3ff08c91d5e25f8464872301ac3a38c2718523d24025868b074e37f41dd83b91e963d1426784470722021c7cf43919bfa0ee47a284cf0d16111c2408107072235f410480910e86203c3cf87571e9a0cfc3c6824e8eaf37f41dc8f45099e0eec7a583a70ead44661f383e315c9445e0a2911589660592889c031018d441e19f84cb02d943f686f87eaa16313cc1fc835c9ff3209c42a87ea8e8f01ac7a083af1bf901ae025868b074e1d1c03590b11ff20eec1dc90fd220e1a6c7ce87171f35441e7c68f8b0e2f134c36985e90e3a1c5c158834106460c8424f839f03c54416398875590aa1d5287bc79b0e6721243999046a1cf0e043f3409d87064222035c7470096027487b91050d2a441c34a820721ce021c34583a7015201ac1dc8b97173638647cf85e9089a371c0aa814509662782035cf950bd20fa41c0806aa2233f7c1578d0d85160d02035cf8f1a1a0cdc0e4803100d6443e128910d8e6621243cd50f7813a1d1c02591050d2a43dc883c4d51c320ee47ca51059c2a0ee47c850f78d2a439c1d390f707721d5c70c50f7a1ce0e9c7ca87578bd21d5a873d0e707720edc70b50e79c220eec7c94f9f9f3e11f282ec407080a43427cfc407083f101486d409d8e8e012c34584cf088e1204083809d025e107c70a8e7d02820cdc865441f899e1a2c2238481025e041c34a8337083e386474081412195107e34584cf088e11f41d3841f219e1b4c24c89258c9e417220fc68b099e111c23e8481066e04bc08383a7124a010c2038405083e04f4865441fa15e126c20f80db01be4412632c75f10a61d4c063409d80961a2c3a384cf088e1204083839121ce02746c880910e86203c3cf833721ee093a04ec68b099e111c23e83f90902041c1d38695026a02242038405074a1d5c04e8e1918c631941dd90d11f3d02762f4809c8eaf0fa4165c383015502760448337074e441c08f80350e861cf439f880f10aa21243cf876f0eae093c0b180c7027a027405b849f172e041436886d50595442e2f383e8a213126432780e3083d441e69c83bb1b254416857849b093e107c36886d504fe0a1c0728621068221c41d284ef0055440e4248756924b371c1dd8e7e9243248416d89248feb213c3fa51018392411e018806a9733097416547e78be20fa23a3c04b0d161f9c7bf90470d2a1d1c5cc50ff8ebe214c3b647479f06111c268847d09a2111c62583a71c1a0eec7c090cf0da61d1a87ecf850d363e423f3c04b075e3fe43f38986a1f7046c73350f58fe61dde3e587768fcf0eb41d7804b0d160e9c2238e151736385c34a87e6a1b743441d2505b8c9e416a868c5890b0e1882865d06121931d7c429876d02c5430604c8a62a1631a5434b8f88a08f3dfc34d8f789ff3385434d8e0e9ccf0cdc0b44b999ef60ee4706498787560ebc70847e79c3213443e0d0cf0da611f43a3d05d09310ef610f89868097012c7a483bd1e86432c1c7838d0b2e20ac41b8801097e436a1ded0c100963d046fe8f49216235f41c783bd10a620948658596877b0ee47a28447099e0eec7a583a707221d1c3af83bd090211fc31b878b027a1e3404f8049015233ea3c6c2291df51e2e22390cf208e127a1dec107025e399c0a09060862f3fe441341e38bd2077e36985d88097046c02540d18cfa0b2a025d0c921ea430419b838f03c643dc2cb8825104e20ac4298855106e1c8c3b787990f8a094417482eb05321e2c054804b013a058a025c31704aa06945cc8ded197a077c115804b1c2212cc0b6404b87220e2c24383bd0fce213c3d882770096058c068803100291e2e70682291e15078e3c58337010e0e441c7824f0f321e5c3cd885510a62124413878d0f821d1c399859705d20bac70a8f7f1cfa3c4c15c8263077202a40f18f911a22)) (q (ReplayFast.packedGroup 6 0x2928ffc3b30a3e0d828fec5850b06188231ec63d04e147ee2088362a3f33bf48b8c57b02e245c28fbc50906aa101420391f5a27a18842c283a4a3e70a2c11e51f18dea018a8edc3b923b547be155865ea3db00a40ce51eb8a2644aa8f4c36520b23fca8f3c4550c41477e8ef9128a3cb0134017812723c741dc04651e1a26602328efd133217147768378064a3b7053c05051d98e5e3fb48bb51d786b20d5c1d285030a220fbc2288620a3ab3fbc7f951d384560ecc2bd83851ea6147c8e8c5bd106620d480787d3103e473e0058364a39b1aac2d648498e861cec3c88fed1091472e00580a2a3930de428990889feb00dc0b880931fea207a8e3d1b90e921cf404851c5838201a28cbd1970145470e153863f04d94706848824ca37f0114289835ca37b3fb48dc51bb89ca14f240ac8150fb546e61148ff28e671ccc39f51b787da10728bbc3bb22ed46d62c085df0b5d41e631f9078a36710ec07c518f886a463a8d8c73f20de401a8d7c48d235b20343ea51ab8a2216cc31b835ca35318dc35e51a78f9e1cba8d2c5b308f60d728d1c00b013d46863698498a33f02ec8cec11501e9038606e80e10055466e3b2874d014146663a480a0a32f3f9c80e51958d26166a8c9c17120394646298836aa31f129c232518d879240228c5c357216318ec28b41898072062485880cca313016401551878d26165a8c2c22923061d240515183a01e02042bc82290f62004c80e51818e5e1f3c1b1500b8452402c82f517f8fc61ffa8bcd179203945f63fd8464a2f70fe41ab51798f261f928bbc049201945d61cf85d2a2e71d7c40b517184664072434c7bd10d145be2cb839508cd45b628385150c4100467f5843b002203d28b5c127012145a67f5843b01f200460088724a2cf10ec8b2c0bb01f1458e28f8364a2c30d942de915f90721f5a8aec04900c9456e017808ca2b310444295157809202828aac2092171433e1049084a1970f1c1b650ab8092028a84ac73d210b00d40475065811e0004051505f8af2401611481e49fb31a0c1958b989ad70f241e28f571e8225361188ff290d7053c418885b8012028242cc573046216fa42ac53106dd214e0298362909f3fb405148498146002c80e478b87921e2a423c109219501fe03f9084908b00d482f484387520f4a41ec2071ad520de1e4894c83c70f240f14831810641922a0c64b0a81078604281e083cf02140f348238c8a3f62295c6450a5514b6322852c8a53191429441e5810a079240fc08520090b0e12a82c2882f191c20b46598c821962366c6430d991b2632186c88d97190c36540fb810603ea079c08301e503e604180f881ef020c07b436186960d821b2c34b06c903d604180f4814b0204052426784a6099a04fc081013d029e04080a681430204050436386960d8a046c07f0119024603f8090812701fc04940d184ba03423eec3c721291f361e490ce8f7b1f343de47958f9a1e523c4c7cd0f111f2e42787dc84ef213c13b47c98f961f223c9c7cb0f251e0e3e587828ed31f2c3b4475d8f961d723a8c7cb0ea11ec642a87b0802b215400a477b90aa1dea2bfc83d0afd205641e88148ebf216c3af481390b62162407c85b10251ee642d87b88547203c1514807901e21aa3e3c80f0f8d1fe641b87f88e4f212439347f79092207a3f1c8490fed1f4e42487d28e4b214c39241ab90a606aa391c8530e451f8642988308fbf214c4034601908e18023eec8430c011f6e42286008aff208c2bf43978fc20e5a3dac7df072d1ec63ee83968f0b1f8c1cb47258fb60e5a151c7b5054509de3d8827683571e140d540158e4a0052393c72700291c8e3918014a0fb02240aa4ff3876a02047f948c18c9a230281dc3f520f908f6325823ca063193481d47098c961c22361c0890d8540a632490289167192445946638c92198a4a4c6491291076e32681da8203022408040fd811203f2081c0890205041604481048db7192c36d42cf84ba0b3a166c25d05991b7632586dc81ff022407f409b810e026a330c6490cc11976324865c8cb7192432d46e18c961b82060c261018109b612d826c8a7f193429f453b8c9a14ea7eec64d1fb914f6326853c82f7097c0bd4fdb8c9e3f6a20dc64f08351076327841c8843193c21046138c2642aa2b2c5652061203641b880ca0bf01fc08880bb20be024a8a9c045080e14541ae5151878e0e9289ec44b227920e64078838a29f14042868620a29b0e241ac514b80fe15e40fe9084a2931b1c2df514780aa015c14a51458ae616fa8a1c4f30b351ce63e58738a283195458847458e8a1f2c3f983d29ffb18d435d47af8d36119a0d1c4bf02d9066e13b86011ffa1eba00ec1a3003a066a89fc3ef08b144f62248620a277002c03147678f221d9a3d9c2770f9a1eca3b0c8550ec11dce0b6904700d701ac3b9503f855a0d023fed03f0ff944e63fe88550ede05b289bc589074944d60848e709ad708246b551338e621cf642a873ca26300c4803512f809a43aa896c20903de3c12895c04506b144a6017879ea24f01340324d6b83e235aa892c44708fd448e34086dea2431a6c2cb511f805e0724047901fa03e094288ec3ff018d446e32a8daca12f0c8c84b8158a1d31314233509784fe0d02614c0610155210613e8238905b0cdc12748278a1e3d4a40cc84f10311e863e587a09003) (ReplayFast.packedGroup 6 0x35ae005929c99fb0f148194c2d878a0dba4e8c2a901d1005677e80b1257a33f46b58107007604747a78dff0452026c0848e69089a00540438379205a27447aa920d0b4e30ae11d8aa693a335ac08e8f4f01624af467e803b002a0de41ab8405205a18ec77e81071bfe08a404d81091cd201640438c2b185a163410d818d0a1e064c01590a5017a03a4157827d04f608dc54a8aa702b617d44e890d1231a05627a0cfed255d3aee010807c802b00547a0482788a6056200acefd1bfe014c040834b01624af467e803b1ad6041c084811d1cd23d3c226809b03d208a48dc8749201e209c75d8171007207849378014904f37fc02983b51ad6041c058811d1e9e46e43a587d306c60424734844d241e3d5496082b9020602fc95e8cfd016235ac083803b013607a46158c2d22a610447a892371eae474c8b18826a58307c41da900a8fcb1d443f252bf86ae0db4202841ca57b0184059513ba2760612413c82720594aee1c4902ca57300cc8c052b78012018a95ac451089e49fa959c57903e21654958d0830f094abe02983b501411ed63e987b4a55b41b43b752ab8ea2488a954c5790f6148161c29204a54f1234205836ca54b008408152a3878e436a950c23101494a7e11481e0a53b15e40f8901ca53708a494cc57920394a5e08180d101fd4a56007901ca01b0eec80652938d261314235529185361962947c2331fe5491692280c6a51b1b1c4725287890211fc31b86790c41491600480648d0702ec922432b8d060cac36e523d9152455a8fcc44d02b20ca40814d6ba47a02c402180b31ad60de41ab902d0c7601648fc83c7250e0db291ec0b1008602cc6b5837906ae40b431d80591bfe47e47a783ff010e3d5c20483ed07e20db41b8802b078a0d247a89205247a3d5293bc8130d3948f621a83bb010215cc936918f001a49ea6b5cdff1e820ed402980b1008647e47a780b3185630b491e8e691ad640b41ab863b25063d442299277231a43442c083f11dfa3d5425f81f12372402c3a682b921ca0414945c13d02c949de6ff8f4100a63d5c1188ff30e921d2c83687d324ee02c481684f3240a143c7aa8ebb1ea7080c9314d6b9e9e014c1da923d1cd202c41ff8087070a3d4c25f92311ea2114c6b583a50ae24a247ab85811dfa3d5411491b903e21d243a7874b20da42443f18595049a152c21847d58ff21f52944c05322c61f643a8894c9ad7014c9188f5107923d5c8b187d90ea235aa943c3ed08114a16077858aa507052c256922ea503115c22a927f8a061444310527d809a00c48b191a700c949ee80b8396a4f300c48c05277a2c63d4a93ac74924e741b4931526da31e488c3a88804a47b02ec91d51f98162010c0438c2b185a47e491e80b300b20de4816835706de101c202851909ca44f431083a50b121a142b88efd1eae08ac6ff83bb24da16f4734883b025e1d44080813d014949b60a083bb014a16f441c874ea4d7012491352538062012403287310e5e1d847f69226a47b47e40588043010e3d04059923d1cd204bc226809b074a494c75d926b205a168410d526b870a01e403d8f530386233a929c0b1025e37fc1da80530086026c0f4844d185630b48a9821524d643447aa8efd017e49b4805523d81663d048fc8dff017602c40218087185630b402983b5028248c40508f510e921d2c3a684470eaa1f4c87283a502ca12942658f5924e2031c01c8ebb22a648f481683570a1e10147a990d124a548f61c283631ea6102c8b1923d093149c62118362a4df02dc936c2b9020547e61d391f9078e0f146ff8f571ea2052c259823102ca48ac0525269809248c28fcc0b100863d049348e69025e026c0f480b31bfe014c9188f51079235ac7ab8749201e49ac8fc8ebaa4d702c46ff8f570462010c04d81e9241e3bf411d91d3132240b428785f4a4d33d040588043017649a467e926d06ae0fe49378753018e000493580391d7549ae058902d1e82143c7a98dff074e49aa937cfed1fd649147a88d6b1bfd49b61d383851ea637fc029926b828248c40508f510e960f243e99252a333020c1a58053028200548cc5269809a00c489387310e5e1d847f692271bfd499e0da84ed02f549960718420a4c715cc2ca517d887649142568feb22f9498631a8516a4bf0edc392525d821611040a2848d1012202c3b087d301ea00241b1525ba02e119292cc75d1009495e1fa90d8a4ab0fe48c75253a2c63d5a928c0350119456e8ad9126a303449c02683b108224602927c44708f9456e398873d22b549360179215224d492e16092498f7a1802923c177052949160a2844101e9478e08c91e2a48715ec80e51638766458a920d1fd074948fe21d814101ea43fc0b25077809241da91ec6d31ead48ee21d8141233603d291cc023033d48de868918ca46b1b4c27052339fce0292918c14b096648be911922d82ca48ae872874ca4531cbc7f692238772488a913c14120c20282912c0bb018d488e0a580a0a4430804049521f80a60ed40a0810b01423fbc046521d816e041290dc581231b02248c652198906040c068c32901a1485e0e29006a42b1cc4909c73d211521561e38854a42308a40b88ff0a41f0854020809aa41b16048a8520b811a48263ac87408a6714cc1b852078402023a8f7c63323dd48162849088a3ff10448ff52038a3e2c12900c3b9029e))) (q (q (ReplayFast.packedGroup 6 0x50961c680a0a08b18fc82254239ff2165aa10c6b70b61482e90580c4a38f07bc8e3541f87ce2a82a0ec6311665506e145841ca8331d44408541786020d12a0ac0a528273d3c1275411849a0a74127540f83fe20b2a06c13327c9502e097809aa8130eb402982310146501e7f687e9108550160b8881ea80700dc9035401875e01240e490a8a7ff1ad431053fd888e0f049fa53fb8382080412853f9a0de44029fbc4c5067e05b29fac4cf093d4fce0ff93a2a3e301248f89176a7e345dc11893eaa7df4eac9b6cfed26d93d5e7ab874a908f044c0a08337108d4fb611493ab27d73d3c12653e580824f92423c84702c648ac8ab53e9845209329f3c3370246068a9f2c21101354f8e19b816ca7c304740b253dfa5960f629eec033224d4ef602693bca7b70a3c0e953bda77a210a9ecc08b01694f5e154826aa79b13249e653c7a78e028a9eac05322c54f4e05d875501894f461ff842aa47b012491e53cfa11a1b0a9e6d2f307b14f2e3f187eca793013c0a380a0a78f1d3c41c85be8047008c1a4836ea42f00cc90b53c587660d929e1c5bd10771e4c41d53c1877e0df49dfc05906dd14ee272853aa3c3478403153bda596019a854c3d3259642a29ddcf570fd94ee60269007a00e469c8b153b78462408404853b5882226629d9c14102d21dbc3b687611fda029404f838d001203d29d8c2a704d54ebe0918e66a75b07340bb8198a75708a4051535789524d5a454c23311514ea61d683d4a74f0ed441153a583de023a8dac8670d991e16285821523690e5e041857903f60aec1cb87850eca1e4407c800f26394e8e19b8250a557456402992ab0fb1467621d919c8f5f048c25684350f5d4e860f8857907aa4cd67fc8594a54f0e1484451f786ea0d52429c4350fbe3fb425692230296011c95348238f9e3fb402988530142102c99a417582ea208a1b2c04d06c914be29791f6a73f039c49d539d8282468a8adc12122b54e6e1ba8356927f1a4c49f539989a617bc1f4539783ae27aa9cac63708114e4e2649381a7020f62964c44709a24b22997d32f01211b2633386c88a67017429952f9825e4be2250c07709414e4626383d6a71f039c4a1538d80f2039a9c5c04306b94e2604c821ea65343949945387809243aa9c2c1190236360a9c1c26511a94e069659046a3230f1c8c8537f86da0f741e284dea6fb02a46c1537b86ca4b141e9537989920f429bbc029033d4dd601f835ca6e70ed442952b3824a082c0494c2d88ee18dc35c4497892e0cc43704a6d8266026a532d0d9185a1072530c41d1285297e8b6804506b9297652e8a6d14c20b4c5324a5d94ba298c16d8a5e94bb0b5c16f8a5c8f2b081c0f882031d4d08d604292b281b308d43ca881a81ab036406a802a91530ebc02488a901454dc65c1804916894dbe0e18a44a6db1fa41e9486b9fd63fb41dc886aa6d71d943f753698bc24c3a9b3c05326214d9606f802aa6c718fc13753618092027a9afc667146e1a7c4098864a6bb24d449b842712794d6e1d780a4814f014c1da80a6a6b312bc9abc3ab07ad4d561d783d2a5231894948485f8e56217a9a9c64d0c96174a9a8c04900cd4d3e02d836ea69b0124988534b87420a1c9a4c05f21314d1e127804b212247729a2c24f1e9e3fca418d2011fd220c28a3d14700f92c5e51c8b170a962c7a9a1c3c30bd20fa29a0c38d07a94cfe1ff9330a67b15cc1d68724a677049c77153398fd64b4a99bc2090b2d4cd609e849aa667216c07a5331824e4c5c997d01908c94cb63f583d2a657405c994c7ef07a91ec621a83ab0f614aa604292a8a64f014c1b251a383e208a412787990f2e403c7f691a325394c9612787990f2e1cf47f6808f0002027a929c10924a54c8e085820901214c861148eb0a33f10ec8cf531f87fe463a92ec3b10822497298ec57903cd4c6e104808ea6330f443f5873d262f00d4974526b809a0d8a4a4c1090176031c3a98fed1fd649aa2b6c56d12914c562298100a62719e433d83a4863b0c7436551d3802e008c0d04b1986fe016442a4a7d8aca29f41ad471d8e3e1c743168948962b00dc27d91d2946f199c3654a35962a28ec51b854514692c5658c854b0a922c5258ccb1d0a8e2c62988c3af07a64b5c051530f8b0216c2986c6770dbd4c2e2f683e8a613111c983c3c907494536022914ca60b0e3c2ca5303875a0f4a97fd2ff22c54c062a687290fad4bfe9628842a5fb13041e747a98736420424c83310db905d60ba81a920391e1e3c387a8a433486407f52fb873e16ba97cc44d08fd4bde1cf847ea5eb13448d052f3a4261faa978c6f522ad4bbe264803125ca0192976d0d3211d4bae01792e982420232973c0310752132489392e5a5960f42971c44d020546861e491a0a5c3405c23152df8a1246d296ed271018d49ee8c7843524f54b6e2c28583080e4b662028620a5af1d443f952d183ee4b428ccc0bb23314b560a080a0a5a7130c1e852d18af213ec2ca92c70f071e0c41752cf8fd20f3a966c84325971ce43f948bf83ea22fa8f1c02f23c54b26355847ca29b144c8a652c782e20612962c7d30fd94b0e87e846aa4df41b42ca51dd8fe20f4a8e9c5951fca023a84ac43b0f613d5e01891dc9eab42543f54f51849a02947a7cfed0f2d3bf627484e500560dc41b783c5207539a626884809bff08a47f6901b201a) (ReplayFast.packedGroup 6 0xebc0978f63022e3424969848f0fd23dac3e78453070a0de47b88f4d09c2014c8b193a707923dda458c11701523422337ce0b022e34240548015075e4de408b8d090076026c0f48e0b0fd61fa48078fed0cde3ddc806800b103e3c22365c3c5074919be3f48fed022e342405480150cde3d8c2268e0b075e1b2c7ba8f09109f1fa47f687eb201e08a46b593aa8d97021c90686ca8cdf045c6848e0b00760ebc784866f1eea483c04d8ec703d205c4114884f201e078415c92d30fd23fb4052813d02964c547b5484f875e4ce2337cf091c160ebc99c84c3201e0ebc0f8822907aa4a643f4800b109d123e261814b28da0f3422d848709ba10d41d78081188231141e888b10fd61fa43d883451fda1f7c57180a1014a123c19a833d046219bc0278867063951b61d781171a120f443f48fed0142014c1bc8f4ca8d71df43c754698e66023a237c46f0749519e0249222a8cb10d423354638e5a215c34f510b8786442a914c04924520192341c1090d054b9610a85b2822f518c08b801518520f4c3f6906f208e07240e08f711d8e430c1bb92e4a8c7045c00a83af1c154e0626481c9270148960849224a8c304bc2618f62a8bf00cc0e093bc822f045c705545d8c62196aa27d0df20da51342324117a89e3dc40e490f7022d1b2e7a691b91e11045ea278f710392045c7ba945d0d960932a2ec1f11e11515e0058184a8a708ac963824d0efa1e6aa27d2f11d8e382c02481c1022e3dd4101803328ae3c229cbc40508da436a995c4f322554c2e2799262a5e30e04976c50f225544ce017912922664c6a966c73500d149161a5843507621c923bcc4f306a9045e97681171e9a1de496680148ef3045c7a6804d1c160ed43bc872f1fda513a3bcc7791b0e010c31991011ee11de63bc8f6b248a1f6439c92ed822e4b968978f4ca48b045c7a691d7809a47ea3bcc7791ec60f042678447022e3d3402690eb0e5e4e9c70548a987024c2a3bcc11723ca3d32319c3810a120d621ebc46507564caa08bc6331b0e0f5c7b18117002a12ec3bc91bf27163b1c2848f71038a4e023bcc3d71ec6045c00a84bb07f21de484787390eba214e01892448ef30f5c08e8f628c670f5c7b18117002a14be25d9317024e0ffc976411787ae3d8c1df837523d63b1c297863307d212944298f090ef222a400c808701120d5c6c38e7307f210ec08b932e8ef305c401985b5261e13cc2848f771ee2071496387792036207a454c3bf26261af48d4863523ed18ce1ba91eb1d8e18cc429c1eb1e1118ce29783750bda47ac76381c100c24e5a297c37523d63b1c1eb83bf038207a40198f63188e310c2978087008640b427985a11e12382c96391d70ef23dac1dc88528a5f0dd48f5821887af4b946238c4307ae101c8fe852f077e0dd48f5863311520fa423683a5010e0862454c52f06ea47ac9728c4718860f5c20391fd077e18cc2d3902d043118ce03086330bda075c7b881c901ce23da319c3e908ee16c2297c031002a14bc1e38e0b1eee22a4784452fa5ca0f5c6238c430c663dc41bb850906b2005c00c852f06dd18ce0e48015188e310c20391fd0c660e9482392cb25e118ce04380890c66361c0888e72a5e3111c9ac8f6aa5cb46fc9788ec71ee200cc0e292e52716361c82387310e7a514a972d1bf1d8e4bc47b881c500660f5c6238c430a22140c93f91fd227a1a8c241847d020e1294a2e80150c660e941d38e0b00924b940334633810e382c3198d86a8bb0efc9cd801907490f5e30d8405089246fc76392f11ee207141eb8f59077e0dd49cd91f7002e00640218f0906de48341d28d871fba16840fa89ea87af10148df8ec725e23dc41eb8e0aa5e30ddc854c50906a90f5e02481c50066019c83787ed00920ebc224840521520f5c6c384a525e24e2c2d5847ca8b700fc1bc8356a8b307040f580490066515e9088066a8ab08a41d783d326221fac005900f2539514e04781f51e115146017915ca79f0ebc96952f1810e494c9788e73076a0eec2268f4d241a3dda978c049279e4bc487553cf827a0504739812f279d48463978fed0e62403c9084ff184523fc28ded1bd0e5d513e9d58f089eaf01247ab900ca88b0fb420d51b1a362023a903c1c3258e3c223abc0370706422401f83570c760fe42799449188e310c90387430e7e1d048419103202e498c7bb944d0eae3d8c20281191c16031ca2280bb1ed648dc7394757870600fc1ab83f902421d5aa26c3950b29512e27991eb1eea16542bc8f08a89308241008f7523d63b1aa23d2eb22d634241048201070642247ba85131d8d51160a583b921161cec917cfed0d960292434c14b245d1b2e1148f088bb70c6c33982bf10d21b2a2eac5db07361752378d43d0de24a428fdc3b123f5510e06d80e8a88319b434f50558112021c82a543f85421962193c327046d15b6318856ca05715a4815543d8c4a099aa1dc70d0562400aa1cc7b7058150de316865aa86b02240438dd50222351aa19c66d058150c637486cd8cce1b32a17c3270bb147be013801923de40ac0cf542d8452093a3d2c10f2765079643287a504cd03e680d8feb03ca07841ca800f01f150ae1dd923322e14f1e1dd93c6a3c319cc3664633805e01248f042ab8c660aaaa12d42501e9013e027805104ed50a600493aa90e341f443842ab85561982a13c1710305)) (q (ReplayFast.packedGroup 6 0x43260a290c90d0552f608d80c6a97715cc1d98724a97307ac78f54b7a81a0054a5ac33728791e76872879ca9670c943705093825e113404d9093090552c634282cca47f0aec91f509383d2424aa57c4d108fd52b61328182a957081c9d144f182f213c2a54c13d02d5529e2bc81f10b2d497e042925ea94b0cdca4c54a3857604344ce54a1821a05b2734c4471cd1527e122816aa93b081c34d949b8ae6165a8b7c2070d36048c8b75499845607b412754978842250aa4ad01b2539524e36984d10e3d524616f86f0a91f096c12f819ea91b147c9b5548b87a65226859824ca90f0a3c13e80e8839f073c0e68294a90b1044a185483848e090c4ff43eb87d6066a416c2071059520629d8b1aa8ff0514a3b547d8af207dc8c954798fe220e4a3c439788760e5a07cc1ed01f151ee26c8b0ea8f335dc9b5c57b26d500a60148198a8ef04347335475a1063fdaa39c207224151c610880149fef07c47fb546d887651b2a37c16d0ffa11aa3e1c0c522061f0a3e4c7c9105d033600780cca8db043c232546182360052a25c0d7017a1b0a0b4c33f097205a2a24c08308764b4c99e87e8a88f04bc2268482a87b046c0b64c658d06042405d8c64a8630514220848ca85741b43cc4397821a0e5a07cc337021a0aec12780f90f2d4fd609793ad889a04029ccd28707494dae11585bca6c70c8c1a0534b867e094299ad33526b14ce609184ad0f5e1ff473351ed803647b2993c25b04be068298aced51f4e490c78c52c1875a0eac7df52ab8c9a0dca921c17124854a7e090918ea4d70ecc935525f886a15ec92f5251809a458a91fc441028a03da91dc26104ba040a7e0c4b7099a3f02917c745011d479e22b91e6a44f1fac9ab5211896e0eac83a520b8caa10c2903c63904d91e4e3c987f284d309a400e51ef8d5a4c328a4c3b72291478692287e89dfb183c77e5199876a46628d9c109244d466e087923aa307043c91f500b83e2402a8bec1f1230545a604191688023020c008516783d64842832c3af20c94566119942aa0bf0ed4955504587524b4a58ac20f162940ee02992c09feb043c8be4f7783de3fd2378c29b0de13dc622393f49ed722cc8f74f63876a45624a4c03112913d66142934a9d8f0cb40ac4e7383e2417a41bc5e9106d0e4e27783929c170a6ca1e4d87807a4eb26b5c315286132661da9326990f0c6c8f04c7987824e6262fc11522cd0bf617e90449887010c1ab42a985524d8a61ec0db20b52f76327903a8b630e6c2d84b77867e093a5aac43509191d9609e810487271a142c5438b84b209548d9432f865e174a065c38b16ee04641c58b7724a21d945aa839318f20e2c5bb873f2206032a5ddc4e51775032e01f838306ae0fe412c8253006a032a5ddc5551fb91d961c58b77005e046462187590e82422a3abc73d1ad50e4e1c58b77075e0f4c3f5900f07261d9460e439383de30721c5cbbb04b20e2c63c83af07260004016803116aa026c0838757190e48ec2618bdd025a30f419b825904a60ffc064816d0eb7440c3b84393871631e41d7825904aa1d6c0838d870726321c0978bdd0282466c07943939b0e1d6c083838b18f20ebc04080b304b2095c1c98c5f069632621c9c25904ae094ca2d83f9019a130c3a991030e461ffc1c984649b0f1d6c083838b18f20ebc12c825300a6012462f8b5528b60fe406687590fde361c9698c869b0f01245aa8757820e04bc3ab8bdc988b00ec04d475b977634221c5cbbb1a1202a45aa80310092020412c825504a6041c622838b0696317c021939b07f203344a4875b0ea61d645ee87c71fda1cd409680a300c630f4122824105cd311612c82570e461d4c6224d098086026a64cc723188f1fa49694c45820e310e12c825301892ffe1bc9088977707a460e87650f221d0c5dd800117fe4e945bb4bff97fe2eec0248b55183a07a43b287910fe202a41e98c7897ff2eec0248b55000207a460e87650f221d0c1d793a518f202a45bb4bbb83d230743b287910e9e1e3c040825904ae4eac5dd838b0e4d2eee0f48c1d0eca406c41287910e9e1d0c1148ff32756317c1c783af18f22eec5bb90b9006e2d545ff837d21124724279859519312eee054803116a91d9612a8257253d1d5e12c82550eae2ddc3b280f302822eea3b2c03b04b2094c3b1876522061fbc06483f906ae516c1c18c5f108631e23abc25904a600d4905436587520d92247c44d0262120a08bcc43188e045c6848c451eb200fc1c18f6b1c1642241ab863b07f2123c6c394490eae3d8c20280350232024c39d873f1fda440c0638009017640347bb8e728eaf123c6c38c451eb2045c68483832892422427987571ee2511c3a190830f02512c7638037240d3dde91b8f769eeb12b421a93309ed7123c6c381191ed63dd40a58e0a9eeb3dac2478d87188a3d6408b8d09070600d401f835707f212cc705886902ca3d36004876f0eaa031a784c4b308220ec42464757988a3d642478d87022e342490292f11eea1d5c7634d6b8fd64d52622c48f279a361a620c4c902c9123e08b8d091c1602a400a83af09920f442478e73022e34247058141015200541d7922f0fd122c61df836c8cdf4d649b58682891f19bc70588b1002a04bc7b183af25a61fcc3bb848f28c2041c08b8d0909c224dc0b6809900ee29c41238a32891f19bc70588b1002a) (q (ReplayFast.packedGroup 6 0x29b45f781eb182607a45f781eb01da34240969573008e2f245c48c27875e2b4a5f7c0ed1a1204b4083804314da55cc5f78bc5098610ec613878c9e9f00c40e493bc984f011c3fd8fed1fd646cc5c14397828223aa076c3cd01da0e5c61c8c0714ba55b40258b8f109e4d5254cc22926210e5e1cb8a5d879a02ca499c92d02ba235a1cbc33701da0a0c13c8341079a0a1412e825b046e0e5c5db8c1903da08a44998a8f150e0b64514c09913190e5eab9956d01da0a0c13c8341008e0f3430e86190c16187c103804b126628a404c882726da289c5c4950d16fe2e9c1a5839694532b3cab98337008e021c038809926da289c5bf810d133d289e9d580a102822f22499c28304f20d0404386190c16097412d8d0914ba01c4a79955492433d3c41640edaaf20a0c13c8341050a03b45f18c0703fe0cdc490920503aa30540e18a2892432f8c0ff828504f2074c5a381c1145103b6141827906820f3407680b32ada309cabd8b8e81db55e419b81ed144e03b4ab68be92af62e0a076c3372af2182c14282790c3e0a1c12e825b03a62d1451481c917ea14249c580ed09922484496893308ee1022513c3cd144e02ca514c25d04b627a404c9036944f55e40438285050609e4902823703aa289c27980712059289e0f68a9904522ec40e18a2913d2169c5134a9984ba096c5288a8f15322a1c04c85ab05b22672abdc22926cd55e602182152ac155de1ca8468aaeb13cc27d92a7176155b6043956caae7021c0219098aab309741308bdb2ab2322aab8c171030f00e40c3523ba47655be3f493ceaadb00ec8c4556b82e2466601c9198aad31d34ab3d0e52acb0424620523b9fda3fac42d4b5f827a09741308b5b16be052c082845316dd209e141828704ba098407e88272475558e3a690e518811d5e3ab908a9e833d0439d556184be096c28981a08723097c12d8390aabf0ffc7fa555d806a410c046518984be09848c44acf825e2b3aaadc3a9009a4eec969555988a604124cec9a505b62672aabc131159d555662180b080eb11e4567407180e201d484c5553879a1362a20c62b28812b7e10b809a95a702ec8cd4acf889a48ea560c8d50132240255fc25d04b62b0455f8adf05a62b3a55fc25d04b60b5c16f8abe9583097412d8ac115a60b6c578555186120072aa7cfe524c55536170816c800f001c006933caa971db40b2435b904a1fec2ca846509e60fe41ad55498d164272aa3c37725d95516275853caa871524217554181ce2342a9fd0830fe24b4a80cd01908d554f63a2809083b7076c29d8349033954ee1cc8482a44f13cc95d47b18f62489aa9cc3f918851fbe3f792d2aa6f130c98c54f58d1611aa9e2c6ab0b691f262088934841b046c132820d0d2a1f2290ec2b9027a48729dcc033038a4ee23dac34b086a1ed48eb53018d2653aa8e7c51f038a13ec98093c48f9353d43e4859a887f04a434d846a880318e413843cf87520f3c3f687e30fd21f3c1a587eb255241b42bc80850f6210fc21e841106c210ac217851d0802151432a85950b2607eca3148358ae60ecc2de8833106a403c3e991cf25311eee002929885831eec1605505a3fa54123b4c7690d0554d62a292c6aa67049c8b5952baa561d02a18c03f2131429e8538eca9023139c2c586050a2d1da6a188769102154c600887faa78715142a48184a48715ec9e19242a4234844845552f8072046c13280c4aa5b1044592551581b610820c3c265030d4de697993789ff33fe493154fb83ee4b1a3fbc7f70fd9202e20881452862110408680f59012202c3b087d32a2a03d23b3c1fb29f503ce3b380f2aa57405c98f4b6796ce2d9414a525d89664972a94c5a30749546664d8c9d052907e6a8c8eb103f23b02a93c107263d535e35b94d6aa4b04648a555238d5e535a9ffc6a727fd3f062618fc0aa23544400a5521904229ea2cfc59f08f92c6e58f8b1b0a9228e207bc0f301ee003c1ca81e6aa3f209c08144c7898e482aa8ec4bd2415546e1da923c90b7050442d919caa3307d41058f02916301641be88b0932f09944cb551787520f42a8ac00923f5544e0a080a4aa23133408b550f828a3722a86cb9717361882a85c3ad1c69542683b808ca24b133c8925507876a0ee47a255058d6e16ca174c14b255d0af634782bd05d10ade15b80e8aa070c942ec550186520562a7fc293050203a2a7ec25b04be0662801c4d3274d197e0e292c68c63400c32f8631090553ee15d931d001e03caa7cd2f3260553de37286f0a9eb1a5419d82eaa9e711ec360445988b20e92a78c693293553be02c8370a9db2d445a78294a9d715cc2c954e98c961752a73d00f203953961b38942a9c708cc424c849011d53868f38104a397023c3a1873b0f223fb48e59298a9bf1d2c3e98f62a9bb13549a154db824243a634990e8a9b324ec1f389368b77190c32285baa9af113409884808fcf13543f3524f899e493aa6ac1c10e66500aa69ced916323b22a32c4b32909108e2118164856b12b4a3241af835e0ad2a68c1c92771533e25c833f02d526e62a589b8a99b0b5c12754cb87563f42a64c20103de3acaa63c115018d53162b985bca59f0eb496754c3a6b24b148fd54c19ff20f3a8bcc22b0af605c48bc54bf8a3e1532a3fc21f1b0d48fe7fc859aa2731a6ca3750ff821a48fc87f947e8f5f12b43d781232271) (ReplayFast.packedGroup 6 0x2a4673804927561d243a5900f20de1f1494c5321879217742eb86d30bf51d1624893211db21d1404690cf1de14c8699d8ce71bc602347788491007e0e0c04e83570c76145c27293c11d9e014c99080a30e921cf48675321a642378a8e5c2090452472a99dc0612337022c055519987a63b6219dc375224e3b3a046c33b1ca2023439d8fed09223ac48cc8de2a0970df41f4501d8152339a411c58507360164a2d959b07da0db23f7c5af2aea16b219dceb10fde4e44771933b10463b646f1808d0e7a1fac248833b1de61f348cd433b9d62023439d8fed0e861e44248857b0466028c0058001203a0cec825539190464e4476c54bd800204749d9c0092239208e4118d63006a378c75893b324363bca9d9c4910af608cc0f78848a723023439e87eb09224b4a99dc08d0e7a1fac24894d7099e134476c919ba7223bd23f7c4530112023439d8fed027a378c24880a5255e08cc767920d1de51b2e22980890d95023699d8ee3011a4c5c6b1408d811a4cec7718003000212443f78e512336378a3f7c08d005a4ecc04d933b1dc604b441187eea7674cec771808d00060004002849103d23ac46f1919b04524eac7288749201e207c80e8ef30ae2463299dc08d26764ecc0f4802d000a021c96495831d823ac4779881f20361e5ca52533b811a4cec9d9c0351ac54cee016808726764b2404d95831db23b04083812f1de60cdc7288de304624da626493b2811b02349b48ee321160cec6b152c9842e29b219dc33b026650a219dced92a523b04aa0812f06763bd496483371d82394426483f9017605b43b7875529790cee24884cd06764ca40b65541ab821aacaa055c19cd255067608ef50676021c1a295830bf2268aa94c1072852046c7605429842e34229b4c08d26d24ba46b153699db24da410b8eb11d8212442618de3066e0474a1e876f0eda1d547f6942922394da676c84c31a121fbc0968e510176460c6f147ef9db23b042618491066e50f487287ee988f3fb4623485b8ec23fb442d408d811a358c411d33b10463b8a99dd33b0152339c6f180870782111c26792531ca2535c0978ec10902046ca949540a67702a46738de310463b8c267933b24a6394299dd4d726d1208e08e80a919ce378c02483c109224cec1ba83e324a643ac7678e510e5e114c411533b810e378c0548ce700920f045fc8bf5205a31e495a8ef5074a4fdc2c0876d1de607e67f6900c811b023c04681072676111c26784810d6e07e2adfd091049d56e600b805d23760d62a6dc797049d4da676081ed1d6141760438c43209f41749844f7189864b4c3f590df20da45ba440c2170d5b1ab49b44493841245ac3a187412106405c8c3839529b512467b88de3075e3b641dc8ee907763bccadc95bd1dea0ed476783a7067e02ac02c836d2b7e3bc42c085e3231a0fa47288491092a124c0a0920d0bb2413c44055bf9bc60ed476783bb1de60ebc76c93c10a6a1634ad94f719bc60ebc76c83bb1de656e47b88ee307723ba4ade8ef5071e131419f8eb1045256ec7788581231a1e9472855bd89a64d0aaddc1f10452461ca158b769ee3021cadc8de307763bcc1dc8ee9075e3b641d384cf29ba560c98483e91dea3bc42e38eb11ee204f419f91a2ab73378c1da8ecf075e0dd476c55b7894a4d0aadac68b09e64e2c7cf9397880e4e5aad9cbff2162516aad8c33f0e8256be87281a2ab5b0dd41f455ab805e024aad4c12d27c913b60da84ed0a7d569e0a092aea2f307ac8bc51af877210448d79372a9231bcca4855a5855e510a3c3c2670f0e072aad1c55f11655686289809cab3f237c49382d912455676a5883290d85566e93f8bfe924b111c8d089250f99566696b83d8a47300f491c807cab2f19cc15f55958a2601140ce55938d564da21fac3f501be0302ac5c1ef22d556260e09588ab0f0a1413c95872b16142c0ec559183824d42ac7d3030fd648bc807958d800a207a0efc3c903bd562e12f825b042a483c04a81a0ab1301248b39350ab0f097c12d8041042a06629f7c3af00924fbaac2c1ef1829560e2c09308ab0308a45f1557f84523062abec409271555d63568218aad7207c11590e1a1c20932ab3c20103de2f8aaaac22916cd41963f587e90e7a3fb48324b5f96b605045af551383e22d9a9decb7503de30629b6c3cd0161289e513822b04622e228eec447074946661149512989f1d14a014bef8a1216b24cec25d04b626744ca4a27977a08a460f496380924eaa038c3cd00e202c2076c1ff03d6301a038c28504f2097c12d9573008603b4038821103420664287806f03b101c6076828505060a1c0388237104e054c5138be317062f141148109028202644b14a2781da2974413956d00e2085c5138c1918b22edcab58bda904f04b44134a27aae655b40238a2718122e5c1d7822927562a667f3947c944f55cc02383a915322e245f78827144e2f243a681412acd2fbeab9956d01da011c096813327792a66ab9804717a62a64aba4bd387522dfea3a91dc80e34db41e68bef016603b4684812d020e010c5369573008e021c14282832ada01c4036823718860fe49de817116fe2f4c6279199174d2dfe2618171010a00e4aaa8b7f045223faaaac61d0c32182c30f843b017611943fd8fed1fd61c8c8d9834b2a194ef66098bc918122e2405d83a923354db6076804303d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d9c6178c3304064d5498887eb0fe21fa4117822d20da3fb43e785950b364f2464c93730aee15d42078529102e206c3af87b30c4618ac19e81bf054530c60438c311e8a380c05e80151db24d9a618cd01186a30c4a2d920d17fe18ec1f785032b3644f407751c5806647128ded3df21d534068de8d811a0202f400a923d272549b67fb8f00a47b02f400a81c903823d9475f90c306ee4b9c7a251d983824e4a8eac231262146f605e93d8a2b7213c78051338ae64ac493149f18c36145a110c2150b5d02f605e8d811c0602a4680804913e240b42798f0104421cc48b3906d1d7e47ac7fb8f66a253080c0c24221817a36040548d01044244047b249f184423d9405e8d81015234040e48e0306ea3d14823872f1fda197a110c9f1044141661978236a03b174c197912293e302f46c080a91a0200cc0e08e030092018c8b38f0090ab041c235459984622dda068c0430c6502f60688f450b32340401780bd22b63d6a110d2f11d7d03460688f6506f60efc1108f6910aa14c400b8ef106ad08860688f6525e23afca01873b1fda166468091771c0503462cc8d01005e022c0688f6920b23d9c104931b22661d0c7a2908306ea0884022912b06ae13cc1fc901d0b3508867b38d010392150c05e8f5b1d7e075c11084fb13e246542f48116a0b341640688f690bc616042cc8d01039200bc8f5851306ea16bc7a281e9236141660688f690bc6166468081c90a863afc0eb94030e7e41bc8948f4506ea28e258ac33f022d03462cc8d01005e53447a28375162a3d9c8f58ebf01a2427a58ac5991a0200bca688f4506ea08242b9931b162a1d0c75f9083261644aa2ccd0591ece0e0c2cc5059817a3d6c0909059097e0e0c01f95a106ae3afc1fc9019280516661049059017a3d6c090916b0e861d0484190170b31455e2b993368b33422401f84f306ae16641fc9576a0b30e0c84484f320b23d9497892051d7e3d9ca01874328ea3c0282cc383007e0d5c1fc908909e640747b395a11d7e08040e18fe302e23c0280ec0bd1eb60484104869322d6045c3a190830b2a498c1ca8f692b6e4cba7fdc231213d197e8dc8f0080d301a47fd865e8c0f186c30384089de70e04885437387764a8205ec0bd1cd6380c0a0815502120dcc09a80a924a634021b9c8cd01ce01e44b341fd86ea47aa05ec0bd1e8a07f4680804d1e02380c8de90ea83fb02242268373074a15c405e8c35186200fc1c180a91c060d5c6c09507080e101496d803521a23d9c7b48f0103fa538a1b9c0bd1e8a0f0c7018f6906e63d949ea87d90ea24a3c780437387360e041b98f670c66481428485ed0086039c1aa85ad1b0211ec08c88d886e74bc475f83c31ed202f47a2857306e6027427980a91b0213ae08c820e86e700e41e18f691c0634048ec912681a308ac78040bd81a204bc1ba8c35186202f4055420f841e01fa05ec089089a0efc1d2803f00b23bcc95f836d0d0a02f4071810481a3022422683bf074a30d461880d109d6040c010837289d711346188c3501a202241df83a50d0a2e64145959d203a0dce05f8bdd06e613ac1f1928681a3113482c80d1020541661df8ef5004202fc20e836c81a30efc77a80d11dea0db480ec0212a021b0a068c44d236e2f7424180d10d853bd602d80bd06da038c3614ef386ea0d649cd863b09ce4b62778c36b1dd34d3c8db4ee3a05a02aa76cc2291e01125624a91b69d9f0824a644e51806e023a6f1d05926e5358e32a84bd0df1339e9ea915f17f3147c2b983b30b792fde8ea940297eb08041048ee495f329ac57c8b378dda2cda57cc6e515f12cde3798b3695e31b943758af0902b0a1c30f841c89230ed419dd3eb014502365fb8d63102a3b640468ee906760efc76780a924f2339a19dcbf71ac6021c40a8ed9011a3ba42488bf917ea010c19d8e511de2339c7798ecf27360dd48168de30296455c024874d21ca533c77a8fe91dc604bc226840509aa0e9427392869fd304749414ef39de2339c018808d23023ba2778cbf71ac620540548ed886772fdc6b188151db240740468ee90d061d8c8378bf71ac6205476c803118ca0ceca9c4ec1829e467c7f492ae97ef2fdc771808d1dd23ac698b81272a552fde01a808d1dd2378c0a5849117ee48f46734bf7811a3ba46f1814b17ee205476c905f1d9e0efc02c836d007e516c95f903301c623b25fbcde3102a3b640468ee92676339c1be939097e74a7c090926d100a000486992e8902b3b04778808d1dd23bcc77193570fd641b421a84af09222fcc5fb8eb125524e84a53834f069a189c27f868d10293b060468ee91de63b8c9ab87f30eee12bcaae8d632a4e342410b8ec127c7048c9f155278fd6437c7798ee3011a549c77451fb97fe0de402c8efd2b653bce0468ee91de619bc72851ada3f646b47844ef39bc6023477484af1de6339c1ec87ed20de4e1a779c44d01120234774849117f22fd401f8de32aba358c097809b03d2052c82f8ecf00b2516c5ff8379080a101c77e92a32b663bcc96482311d820cdca0a555d811a3ba42578491006a0f543f5873d274a3ac2aa0c1192ab954a625783d1258a3d8a9c8d05f1d9d0f5e254843507ad4a66279938aa3334e2c68485ab09051f1601f908906ae18ec3a2c4e70a2d02366f18eb1011a3bc4248884f23323ac4114808d1de207c43a28d630922) (ReplayFast.packedGroup 6 0x4452297c02f0a5d46be0a584ad086a46ba932c38d267d495e26990e69ff33fe4981459fa5b6167c9c54f4d829648c47a69114a48355249274fef9fde488a91ec3b526e630cc205839f234148ee32d88b30c5a16b2427c3af109e0f5254aca9515572a843778aaaa3f702847f6956e8027403c954822b00264a728fac14b06e506b60d6802aa3d313a401551b1a4ca2f7420d83f30209461633f86daa303178c1f4515b89864b0c9694631856218c2896c625252249dc42651178066018a682d1171a0a338a88bc1c30382346a405c3b11015430e74d814b1ba103d62598441028a0ec407a9484965b13a40bd47b585621982277c3b10f6911660bd861b0c2a13bc22c4a478296050474c4a45965a29142a28a46965b152c2a48b2ca0f30efc1d2436997ba00ac1b480e508411e0ea7d87831fed41de95a9240a00f4ad497d4ff1875e48ea7f1d2b50b420e927b9d2af25ae545a7b6c581260d3da62ec85d3036e14fa7b3c10f222d3d9699e92ce9ebf00bc8c04f5b9ff24ea27a4d0d126113d160a591149e0b133c780c3c107d13b6622b8455229d3b1e1f883ef02053b0e2a991ba852b096c1538294966f0c8c0ac4af987320e6c3444a6b95f229ac59b8afa9d7f140c8fa4e6f807e47ea735d22325ae4d62703c03f06f2016403e4d83838234160e4808c9a0308148964af98d8a2be2578c6ed15e131d616d944098cb00c4632485987762162620c1eb28090e46022839098770114ab04c398636565a06bc0d71d8d1256071849481bf037c92b4c3580e231d2615c3cd268d24ae0f5945290b7046c9e94831873e4a1a3fcc1f123091f0633f83a48f1b1d2439e94028ca302ec08a883087271e3468286510726005407380311c0e4574024872f1fda488c80680bd1ee656f408b8345067e24aa328c393002a30d405e8c2b1ebe1e3468283811eda07241ba8f4910b612fc82387370e5e1cd439487cf21ca1fe49288f731872102c328843107f21f049c546518ca2195408b84d30bd21b4c38f849d066652a261cc78d1a0a0e4c00a83751e920e047b681c9208e1cbc3e793731c0d30d61c9801506ea3d243c68d0523ae1f6439c838122023db2615c393002a0dd47a4885b0f1a341493c80bd1856101c9c58635249d30ae3c68d05072600541ba8f4924f202f4223885b010e0f041d283811eda07240268c3b187230ac20290d10062401c7b94c2b8f1a34141c9801506ea3d2493c80bd099e216c97c8e6f24a6381a42dc78d1a0a0e4c00a8d83005e44b442d92f11eda0724a34485b90b613cc6c1912d0f1a341476181c118823f8a42dcd830f1a341442d94d51d85216e896878d1a0a00bc1c9801525e244ac7b68375039246c47a4478d872600543c680a9225a360a3c6c393002a4df4703811910b61e3244cc4bf265d216e1c98015011630ec61c8e0710b630ac7b983c3007e0e0c1ab809d0c7601649e0836d09ca14e41f6862121a23c1410f8229186a1144ade86d7074a045c1a288b3113130d605e841d02960a2c0718237138d30ae7b6803f072600541c18357013a381c2db92891e9201649e084e5177646ecad990a520f251fa42dc393002a4bc476180370232024c39d873f1fda440c1c9801525e23b0c01b8e07007e0e0c1ab83f9018e00248068f7316321e366808f488a5f41dc97544bb89761e321c9cc3b187230d475f8d05007e0164297945b07f2101c20284c910b6360c9c280352116550439f813d220648940638e6f016e0224226810500564a8c1c986cb017a052c703485b8a5e021c61a8ebf1a0a516c2028407187630e401f805917fe0de477e913d25463dcc1d68c2b1a1204bc703885b1cdd30ae2978087186a3afc682945b080a101c61d8c39007e01645ff83791dfa44f49518f73079a3c1410d822b084a17d4615452f986a3afc6828f5f0a5e360c84387eb21be04741bc8c4307f201647af918f017a0f141b683ed1cd53afe26483d9186a1fb483790470382072476195471ed939aea2d8bff1c0718ec2044d818e5e43aa61acf49075213241e88e070fd23fb461a8f48988f0ea4623894c8a5f14bc7af4d01a38e3c12620c1711e0930d68dc8f049867014c36983c90bb2174c111851923d11c961d79528801b0ee40408fed0e4a00349114c3189a602f2617c34b29751fde6ec8b93171e45b2151c001000a3fc205ec2a31b024bcc05e90d500290a8e1518e028cbf070c42184fb0fee52fa151c0bd002a0a8c1d6865f1ece3c0442793028cbf02f400a82a30462197c0f483ad042a3afc780915922e21e4480d87f10f2e0f540af824e8cbf02f400a82a3075a340401d809b0cbe3d6c0978e6b10b70504ab492a08cbf0a8c05e8015020e0eb496987eb0fd21d547f6900d00024eca151ce030cbe3d6c05e801509920f643f9877705463424083812f1cd6050462042a3817a00541d782a3042a456c7b3465f9c0602f400a8d01075e4b4c3f587e920da3fb432f8f4506f23404151908923d613cc9368f66884b0e1486143638fd6216c3f442a3817a00547b48ebf18623d9c680803b010e30bc6198e03075e0a8c7b284fb0406070c8fd83d309923d143f587f10fd2014c86f906d21221ca47f687cf01420d8c2ca859b04a2153c20783950aee15d40ad86f3084a194c232946285473da46808b191e8a014c05e801507524a9c27985431862)) (q (ReplayFast.packedGroup 6 0x3f42f58c7105c630321cbc25d04b643bc12e825b05ae0b7c50642e3815e17ac309860b050a0a0c13c822b0472278c50185a7140215143308a0681fb02bc30c8285050609e436e85f700e231ec63f8239181a08ac07e89e317d6084c1a182e3002903f60578285050608ac620823913c6282c80d85a90f2e2824374824a815f02bc2f1858d00e20e5c248958717d64d7c0198c0d2b122e7a057c491072e02bc142827901fa30d49af8c910bd207640e487bb17f630640199589176d1eee64f8285050609e412f825b0082066460c8211046e2edc114834307260b8e19c89fa81fb02bc07e82e300e231c23a3cff720e64eaa171c0fd092202bc1cb8279050a076412f825b0f7601048bd819909e6026410887472ae6011c0e4825b0fee1cc4171906d1fee301a3fbc03100cd0b8e398873720da42442cd825105be0b8c4b747bb84f20a140ec861d0c16097412d933b0a2e55cc023874700e22fac27d901513de284c50d87310e6e0264836909112f2166c12882d90d160ccc18780148e8f01c45a640fd892202bc1cb861d0c1617a43a383e50f7609e41418347050a076430c860b04be097412d817d008245ec0cc809904221aec07e8b59022e072419b903681fb0a1c130825d050603f412d833f0fee1a544ce8ad705b22b123fbc6190c3e301c3fb939d17992d3e1ba902c8e8f17a40578c9704f20a1424881d9072e097c12d83e517622d3c020917b03323054279821104521d1c61b4b4f8c3a182c3ddc517205912461cb956d015e1eec5a78bc900e231c4624933d1156014c2484bc9aada00ec12f825b186a01c4624933d00a60ed47f98bc906761d3c0dd9091033220b4a384bc998e24cf45f581c306752d3e05483968f770e5c03880a9173d0e5e1cb87bb113701c45cf47bb815e0e5c5a78bc917ae08a40388c711136312402983b523720cec3a488ab0e7a403c61a87bb2635226e0578397169e2f245eb8071050a0a0c11b8c710452097484f8beb007a4624044888f11362f3c15d8015042630d49e984f317fd2f5e1cb8c0d072e2f247aa9354979301c45b64b4f872e0a141418279050e2d3c5b68b3b16b655549a64b4f872e02bc5a7807126be31c499e9022969f0e5c0578b4f18e24cf48118b4c969f02bc5e48b4f176200bc1d79324979302bc13c828503b22f2459e939327b12f268aa802f28021d0c9178c8121064c125afc595136f13cc04e43978bd2178c88f839703762d7c5e489b7045209343cc87970e7a403c7f693b2936f2f0419f8035136d2f26612833f04a2484c3cc4b5f850a0a0c13c828716bd0e5e2f185e917ae447c142828304f2097c143825b27be00f40cc819f09e60e5c5afcb7d16b62d7c19f91a316cd0e5e13c8283068e2f241cb821e979342147fb4397850609e41438c251712124c19f8c132aae03a40a9839717914f7e05785e317ae182c30e851701394f6e9e98c14a64b472c60a511f96ea2edc64f957f067e4c9409e8141029655625ebc5e90bc602bc5eb8b7519224d7c5db957f20452f5e13c828503b22f5c88f8b3b167a4f665a393d39fee20944178fed2036434c9d9c2a32635447e88f8b5b22aa1d0c8418ff71711447e88f8b7322aa1d0c8418ff71829447e0e493b3184a447c5b2526f867609341c7926f0f314ece1148ff7285609325ebcc8117ae4e4e2798285050609e414394ed09f64e4c5a24bd780924ecc5b991550e861cec8418bd70af23052640c4f3176213ec9c98b8297af3fac7f685972766325c8c38695190230dcaab91b317ad4ece27984fb27262d84ac09022a7270114a4753918f324e168079192915701c412f825b0376070c5f5803d11560662842c82f21a6421288fc33f223d4df6305861f2af94d7e0388b4d0bc62d4a99dcd83050a0a0c13c828729da070c5a2517b8082523a057c0712676179c5a685e518fe02bc12f825b173e4cf4024917b01460cec3a781bb038242445f5824f00820ce4a388198a2f7179c99e8b9f26762d342f28c7f0bbe02bc61a838d076a31249af880322f61d3c633937d26c145ee34984bd08c6010c1bb917aa6fb04f412e93f502822f3a9afc38f04ba096c84190910b2e461c127868b0d2a319c199801502660c3a9a3c39117054cee99d81d107214cf65cf822918191d1e34a83390e8e166a99dcb190bbe179c61a807118922fac6068b9f153308a454c91b897ef2db46248beb17ee2e7a83bc51120ed1d162ce8744a66f158c1a3932f85120752985c321068d4c1e19286de9a9b046408e81091a991846308840882ef00f40bb47539fda1d4a97dc5792b754bae10192eaa5e752e476d4b31806a2cc25facbf51b4e080c6af52eb83e2355a974c3a30055077650f81dd14154b3e372935ea58b113422480c0839b00ec5364177839a05da088c115022236aa598c127262e482406749b7a74a07bc80f497b90f600aa2a5c54b12f215144bd454b8a92152c4db41cb854206940e549af966226ba961c39303da35da95fc22901f105de0bb819ca563043c6e24b2fa9de0db41e3834886470c8c5974b3192ea15244d54b2f82a603f6a8f80fc948b29145988b2e89430c7c5cc41b186ce43620d6c1b103590ace15984a100ee4f6a18ec6730f6e218c61c822b06394a8601883ff298d4a7e9d3872ea50f210c9629372a507042493bc14110d6552a936cfeb0eda) (q (ReplayFast.packedGroup 6 0x41b441c90b903960cfc60141cb839615cc42c830b16fa1c5c8bd430b8dd2526a0e5cc9f16ea0ce40208393042253f20d3c2830c3202bc36e81a5050a08fc07e8279050e069c64a8bb129da325c11891770e9e424412783e71555069e0d381ca85b72d1401b909d1ca21d0c8488839049e1ba442c41a781fa17b414180af005a0a1411f8a27034e2d5c5ac8b53168e37fc16cc79716ed069e2f682830c3202bc36e82a1049e093419981c1034e45dc3a4873d20da0f9c54a8c9f1806498c18d8490834f093c19982830c3202bc36e81a719410a8602482830c321b741428279050e1e643cb906d1fda45dc9b080a32a32328409e838f0772461c14ecc8f27fa32220e5c28304f20d1c5e080af01fa0a0c30c86dd050a08fc51381a787ce2a520d2c0fd278206940e581a6853326dc93141cb81fa17b49e080af08be02bc51380fd0bda17c49e08285050608fc0e58bb717822e0c5cb8b890ae60ecc620901b201e0274412883309e6157ca7891452292166c5d38bab099e13fa0e5c0af144e03f42f685f127820eec0e58be9181231646318c411bfe403c4128797013a20cc12784f3228a1ba42cd41cb815e289c141861901fa17c436e85ed050a08fc7f9874f2122093c1f380a9043a296c52a86ef193e300c54c8c24834f02bc64a8bb118aa023460a8c410f221d3c4a641a581fa01840168285050602bc11f8279007a0c8ca7e85a70616069464a8bb1186e08c41c18357066e0d0430c860b04ba096c5438a8f05b60b6454f94f3131906960be8285050608fc30c860b04f2097412d85f10abe0d0c35d81a5034e27ec5438a8f15362a7c14c862b0721069e12e825b05420a740d38a8d15262af455b82d30c4a072a0d3c29d04ba096c1cb8ab515222a2c0d382d70c561e1a1cbc25d04b61bcca48811705ae2a12150c9f9140e524450441a5834a09141cb8c3f04622e3a0d2c2830c321b7412e825b034a2bfc5638b0115b22bd451782a10c460e4616d81cb834e1e1a0d2c391034a2bcc57e83e70b722bc465041a5834a097412d81cb15862b5414c862b05b61e1a0e5c62303961b943c48851287d0e4612e825b141e285c5158a2d05b653da185c02d064600f4a7e85a709e603f410892f1176232449ed8b7284c32a945298aa90b4e1514551402d805a02bc13c828503b20754141823f0616064c0578261144e223c0378196861703f40168279050a02740ec402d815e06ec07e86190c160a141418279050e158c2b485f10bda1b7424481d1005a54646508b5706160d0c35d8c3f06721a541f38b0115e22bf2185c30b16f242e43a19091144e0932185c04104224c9a016c0af01fa0e442b185690ad617c42f6848904b600b41df836f23a6011c0e882830c321b740dd827903222edc59e83e70ab60d0c185455b84222d6c513902122a90c2e5e08bb70c32182c35d8b8f06721a5455f8b010dd62bf20c8c23107760cea016c1bb01fa17b405785630ad217c424481d106160f9c2b98285050608fc143805f0c321b7451381bb049a1e6439e906d0b2e00b40438041213100b60168191092213fc450909889ff1b943738ab289232df485c8b58805b097c12d81a114b2296c01686e5011e2df2244c28504f202740e9445f850a0a0c13c82872a3230045de8c611532307a185cbb7061631621c8c55b0c250c5603d81d881fb01c40578c7b01fa06ec5cf823107760cec12680010092014c3cc8b4d18921cf4ab6808f16d9001e1d68573104a1f842dd882f0f423fb41188859201a02941279411062a001c244804f0ce246d2191c03d291d0c7640b880f09fd03f603880fd063a2d340e481c1072231c218ecb9f015e03f418e8c7b050a0a0c11f845f18ce4814191839187222faa230c05303f10c8e61a8573077608c41418279050e05f401c8323159e03a45e78153028223a2191c32317ed117e0578c7b01fa0c749028c350ae6116c1dd823107222fac01c832318922fdc4a6937d0e9213cc9394323aada2db44248c0c863b17d44558c7081fb01c407e431b89e645ea125c5790ae6307a07ec24b066e005419980af18f603f412e825b06360c3c357870f18ce12fc08e89768637041c18e813306350c7630582790c3e0a1c63380e908120ffc47c431b96da4edc5cf430b80a60ed4118833a85c74a9c05a424b815e0b8c2fa80fd0922092c2b387131441092e2a1830b002a02bc63d86e30c16187c12e825b0636283c50b888b145619b4948884b109a204c63a845b049628bc3828a2508be1024511424b90c61edc18e8c39190e092c92f879686371b8c143825d04b60984383871506362794508830112de057419189c086370a1c12e8261063627cc521830112fe057419189c4863718ac948884b109a218c409831b13ce287c50c83010cce25c4230869e863731d408e8673060227dc18d89ec8ce725dc4c1831b895a0c6c366430b802a1b8c12e825b0e160c2c3838711149e287450a89f5149619cc18d830125222604425810928710c2e38580150dc6097412d89e9141e285c5168a2b0d5e0c2c37f929118ce25cc517884b022a19cc18d9438892303f424886c10e171c4c3858a2c8d8303f4171849105a21864305825d04b61eec81b8a2d14561c3c3608a2508f610a451147bb85a20a0c13c834089230b4414182790682097412d8a0f05b6285a171c0af18f6) (ReplayFast.packedGroup 6 0x22863a194029117333c6208cda90c7084ca824851a176500a379cb2716521bcc576484da0ea500a425d45b080a101c5ff805906f200fc1cc83a108961e4c8c48efd0c4120d6459945d06b9204e01f8385254e0d5c280850d080a203e89e93ff09011fde29d8b048f7708a481247ada27a4e623c9c64f0c9a0daa3c4c655096210ba3c3c6b70d5e17ca20fd13d083d1de613f827b02b11c560e182508e274ad47b6470b8af207dc2ca4705872a164a373d39104990e460f583908d83070401991f08ce74c4c8634671851209ec0ec466d8b02178c91d4667875e47ea312d34108c5182e22980fe8b73021c737456b87f21de2150c209054115a625493188ab701641bf807c8ab3080c0e093f08aaf12947ad45398f264c0a27fd407255d12ae1e083a4892304c4971448d8782113c1d2448983924fc222fc4051d7d017602e853906dd0e5e28f83918456490a1a1c51f045620d2191c4af09190c6e8708c40861710d48ca869309564b844154007846220944179083000e1f843d087f110b2093c37793a885b7035407442d7870a4bb2158c57903f6448214ec47908e611ec7cf4275813a1394ad9427387020d62130c1ef2b1a4e92129c25306261eb412e425f8562197212ec62b05be099a0f2c27304ea18ac16f86e903ca28da0d6c03f035a429212dc30920790396072936484970fb45324239a41e144c8df92db08f64b920fcc3f92531069e1df904a834b02ec8c1419988764cc207ec0bb254103b630f8408815f3ec4050408f82120504466402d811e00b40768071015e07ac60a85ed181902be0768071015e023c04685ed17d503b6057802d01da080c0f88be281db02bc01681a517f502be01680fd015e561c03880ed0bda2db40f78c0c81db023c016958516e502be01680af011603b2057c0fd015e00b40f48285050609e412f828704b606642b181a70341066601681e9050a0a0c13c825f050e096c0cc81a78082544c5ba40af805a07a4142827903b202ba07ec02d03d200f4a7e81d1011e00b4038958518e202a45b9408f805a07a407e808f1876559a07ec08f011600b4076c2092779023e2a18285050609e4143808f01da03f45b381a703bb01c460641a7805a07a41428279015207640578be281fb03f40f8802c81fb00b40f4828504f230d45fd8b75015e02a40ec40ed811e03b407e8be316ca02a4ac340fd8a86023c07685e30c2603f45bc81a727822da45ad81cb8766147c029916322be4daa0d3c543011e03b42f180fd16f208ac5b085ef16fa09e4305865d0506186436e802d03d20a1411c825d04b6076459d801d039216940ee8a070dca282207ec54304f2182c2f7865d0506178c142823901520764ac38c0118064cec1158655140d03b60388b6d2af22faa047c02d00e203b404781eb181903b6076802c811f09e407e85ef050600b40f4825d04b60d1c18685a50a8603f42f1861304f20a140be81d50c1617bc32e808e81fb00b407e81a583d6306207ec203005902be12f825b008a0662047c3e5146900b61428283015e08fc07e860b04f20a1c0d381a50a86289c016808f053a5462047c02d015e03f40d381a503964f041258a270a860a14141823f0c1609e49448c590bde19741c18260805b02bc07e802d034e06940e593c10496289c16b80a90532209441787e103f2434c5fc8001011e2da216bc285050608fc16b832309e602a45bc93d3183d0b5e2c685430c3a182c28b8c01038613ec500424b81fa069c0e593c1034a00b41428283015e08fc5cb8a27015e2ef428f8a0314ae070c5c1832309e6169c5db8bf924e620ca0e5c1a7034a150c0168285050602bc11f80fd0c32182c13c81cb04962edc59e85ef03921b7432e8bc1144e282c1308a0707c21bac4ff424b8396069c0d28543050a0a0c057823f01fa182c13c828705ae072402481912a3217bc32e8a2704950b5e0e581a7034a150c1428283015e08fc07e860b04f22d5c5a98231053b17bc32e824b87ca09820e5c1a7034a150c01680af0396092c14e8b5727262cec150c5730b2a20944178fed21a64034000808e853b0724024819116f2289c811424b977a2cf46408b5b2a9e42e20e5c1a7034a02bc0168285050608fc07e8287039645ec02084f3144e53f4ab98211008e017c1ba824b167a07244fe424b84962d5c5a38b49077637fc80588250f2e53342cd424b839249ba0e5c543015e4cec0e5824b09f630049b88190849702bc2c685430c16187428b933b144e28020e5c58d0a86182c30e8517177a2cf45c191cf169e2e5a0d3c02d050602bc07e86190c2615642ab85510be217b436e81a717822edc04e8b3d205a2ef42b98b5b005e42e484e874321224d1c0e093fb0dd21bcc52641a781fa02bc3098551013a03f405786130bda17c42a88559034e2d5c5ac8b5304620b6c8168b3a834f0a0c30c80af01fa184c2f886dd0bda00b41428279050e072ca8c8ca1034e2de485c873b1fda1d0c8418a27049642ac9b09187077204f414e41a78c2615442ac902c834b00b407e80af050a0a0c13c8287034a069c2f885ef192a2ec4a768c9104620eec8bb804906761d243a7933b0e7a41b4848824f21722dcc8bd804109e63054a7e859b2016084416b8c36834f03f41f281a68397012411881910542093c0e081ca85b715cc97882da839745dc3a4874f0e7a)))) (q (q (ReplayFast.packedGroup 6 0x222e5c783a925a61fac807875521be130c50d80430a120d741fc946d179e2b7c096888a979f2f5c6208bcf19d92f5e6838bcf824609940674b8f87524b4c3f987770fd6437c26180430a120d741fc946d2ab63334a5a8aa519bd215e42b8b659b4a357c90291d9195d215e42b9205011a3f145c790d490af215c021850927160fe42648b6515be04b45e783d90fd61fb43aa906f27ba334c01c9224979f338c02691bc96cb2d9426483a907a21fac3f887ed201e42448378bcf27ba0cdc68f949919e52d967738ebd21aa0cdc3f8909116c92f3e7b08c411dfd2c5619b8b14979b0f249a98bc9a0260e925dbc68b22b52e3e3f5900f18823c9a5c1d00f16fb310467b4a1ba08a4b2c9ee4857811a346c7e2831b1e4d0bae0ff82650d2e0baa3edc12325611a7608690f88cd3403c50d457fa1be043c21d8b6708ce19a439687db10ae15fc34e81eb26952dd68078c411ae12dce3f48fed0fd61d8401d8adf025a38b474a805323652db66208ca896cf020c84a4b65a9323ab25acc2c715f108ce02982329387270c8404b578af218a25a9d47d21da18a2373c2030dcd207640e854c94eb01ec53a4b4d80a64fb2119c2330af627fa5a4c1ed045615ec8e84b4783e645c20dac1b50a7d03ee11480fa968b04bc05f92189677101c286938a965f2b643f54af5a9be46e20a7c5710b2903ee15d8441029e48043a48761201e2bd407d4b178ae24c82582c7eb1603437c50e4aff83da207e3f587e9201e3fb440f800b20192bf6389893294b716042f08a5a94e729cc04c89ac95eb003c0f04af3aa7e0ac2578d2a926590b3634382cc95c307c41a14ad98eaa1dec0c44ad78c9a53a2527c739242d274e0f99570938748d42514325864a1c0c98649578ea2423a4aac6d30e19138e22392f4863b138c18e8174928b0ce41284933a7160fe468485b3020e53d218dc22b038207ac18d42599fb21c7a12bc25704b21c8a153c63f054d249e8c5908885fb342417e938a9003275c4e1824513a5057e499815f02b6237a365c08908ae4a8a312c63b1001118e45893c1013a22ac5dd90331c0d033613280cd030d0e3698c838d26610e3e34986cb07f218942cb838f072a0f5487e84628c4b20ac84190170fe21892365d38b09e648fc85f467d95ce2b8c2138ae0862311e423b8310853f375c25f8be500a64d5433387eb0fd21fb43f9814721be1d547f687cf0fc61ddc08e83ff08d63fcc64c843102da06a414f8253019f033c00180c88acf052c75784530f9e3fb40448be717c600fc2648567240a3db40468eb527aa3aa42ccc37910461b2a2b3c13d02963abc1d78be717c60f543f587f10e7a41b4848908b1aae04bc9fa940b0d8607a410d80bf0ace0be42038e69246e3adc2cc8eb48acf113453681331d66021c24790930d5e1ad483d85710ae64eb41d28eb5027a0f1c9578ea885bb4b5c8fa42d58656560c81c41b9843e242a061c44b090206e44a886a105aa030c2b389368187251446f883f01850b5652789368373254c16a86770cfa1a9c3508957124e06e408b86ed068a24b216ac44b090106e615c88df05aa0b74acf892d20a625520dac1b5037200aa56ad1230f821b7a563c3a926f52b1658b903116352b0e04e89f711552afe1df837506da56e41b54abda1620d6242fc2df10bd2ade39e90d690c315cc00385948cb3188c14f865910c235aa152d36704523c92135c2a504d52ad67e18f890a3e3f22559c27f1a192aaea2c8f1a955301c45f5485f8c56097442f869c954b04b456f4aa3855a40fc0c9932e94b310d452c4a9f909e3bea54dc281240d0d06140828d06812a563888344952719243258718952308c41158dee951f09fc14781d8951b4364071849e8f530e7c3d44a138216284a11cd57904712a2e02c8b2e950f0ec4a324a858dc63f02537c3c124ad18b61e1918084bf18b412f48ab870622aa02ec3c700b9299604388e8879f12bc1e74a5b876a30ca52cc08522f1249608e911c857b134449241fb83f60af252bc1092191293e2b3945c854f0a9c13743218642540a420c321046d0cc61908841261508f6198823c949b09f4817425d852e0972525c3b512e11d9e3b0900f0ecd290e15d80f6946f193414682910c96428251ac00f0305284e007800b1fd63fb45094a2f88a244da02ac05900aa4362516c27f20c528ae1198d70944f1f542154a23807e113c8448e0306ad287e5388a6f084e29d2075c28704f203aa50ec43b022a12ea50dcc411ae928661c6925a942f0ec4029814b014248ac733480b8966202a50ad2d72605284e0a09424942309f41368d8693fb046c4fe4a0f87861c360db90310ba5118698b84610e75097e386825e941b081408b4a0b8e260d62504c65509962c422d0c5a10f89281e7f7908a94070ea421593cb07a128061bb919093ff0ecc8b047bf86421efa4fec119023a35fa4fcc38506f214fa4fbc60721611b9e2bc86e693eb09f48dd49ef88f6409a4f4c4470901271654c8cf29383333ca2f8e449247120407740c38186248a4dbc3e726b92676ad38753244926368359362836f174c0db85d89307144c2d74981806e4aca4bfc3af06c60f524bcd06b0cc125ce2f593c492e3082411491cb0af20014000919692df052c7a848f9815223a64748ecf1aee07ac6b248e99d9e4baa455c03f06ad130626094c12329) (ReplayFast.packedGroup 6 0xf3490280b28b2f02346f09279196e48146f2422f845e165c5608043010e4c242b883c9088e01c49aa87eb0fd241b47f693a7255e04f4857939706ba080c38b4ac180a60ea40468071079a02cc953838509e641743a38be68b2f08bc2cb8087261215c4ac18071079a02cc560905d070a206c79a4ac19836206e5eb91b88b2f021cac18071079a02345fe905d070a02ca117c22f1036021c98485710792111c1d48071079a13241e887eb20da02cc5608bb51bea080c9d095b50b2d2b06953838509e641749d08b8a92430e1482e481b811a01c49738cb7070a2e1c82e422f810e560c1178e3900e2517c40d80872b060e145dc905c9037021cac18cc6845f021cac18de481ef1d8480780f6837f16048e64169823605a20b9c29f124205cca048173037e08bc26493a90fd641b4807820324c613cc95385ea845f05cc0df945f045d1ece132811b158108be26493a90fd6403c6208cb8837f05cc2b9808d25ce010c65b92a709e613249d48f5b0fd61fcc0f4906d0eee34245368593020e55346ec417397ca2fac5ec80cb00a602041d4834b1532080c731812f089a4d5498887f10fd21fb4117822d21223fb43e792af2792326409e864501fe02dc01c872702e614a440d87b3067a06fc1284bd997b24d525f5c0530752023426493550fda41bc8758ceb254e13cc9d08eb497cb379ca2f8cc9075238ec95384c909e64e846fc4921853e24843b2940917c9265e1c982710236265a5f2c053075213241ec87e91fda4eac79d4765853e2484a048be517d60f3402192c9016648147b784c920be07fc19b8fcf088e099408d943d0ede1db43aa90f11fda54bc17395a7255e02dc15c87651d412fae046920519d52f960308a5c97b34b5cad349218736248471f84c907b21fac8078c411bed2a4e2648857866e215c1ec49219bca0e6e490839a92e7403c2f5492194ba43543f5900f240a17ae6fa8c411c750e6e046839b0bd61aac0388921042e14249c58bef25b60d0454949218a1225ca1cdc08d0736481465b439b811a01341cd892124f23bba1cdc06100e20e6c10b83451bce375c6f4823b067e08ac073891687372f641cd80430a1246946844bd9888e021c1d285091a124e2c96d847921592e3e3aa80ce8df70cfc37d4921a1d64b2c85f44f78d26508c96944bba79e1fa47f6928f1aed0a7e25d829f26d9119626183a91ee213da1c7c11d24a90a7e4908465171e0a7c5ec8be500a6130c1d48c471ee20f5442782031cd61fa41c78fed255e04f479c8f371e063cbc096845307921b4c5f4c60b01be128a5f2cff117c7130c4278e5e97b329744908465171e2f6414fc4c3109e0a7a5c7c465124229745c78bd909860ea47b883d50fd61fa43e782551be92f661d48385254e310c1fc84f309860f5410187eb023a513a5c7c3a9011a4a9c279895789864e846eb4465924229745c7895700e211925ebc1eb04524e143a4446589860ea4969897f0fd61fa486f87550ef63fb495791b9027a3cd41c292a7188613cc1fc8e61023a03342328393086604b407f8101183602fc163914e92af2e3c4908a5d12ae02325e7c7eb0fe6437c3aa8777179b11ac06782df02d9255e1c28c4307f2014c26183a9023a3acc4ab93aa976f0ea496987e91fda46e47594b8f924229746f28e3900e20e1462183f9254e143427984c307524b4c3f58bb921be1d543bd900f28da37440668393025a37dc0b881eb188238fc08e8465231e0e5471981e7246e0ae4763492194ba24845c7808d1f862a647934b8f96da2e3c95384f300a6080c54c8e6b18223c944308f2b26aa1fac3f4906d1fda1654ad38571231a396a5c7d2a709e6014c1d487471d592df6a2a8eac96db55ec79440cd807207fc066492194ba38a44908e2a830f003c0c34921a54e13cc1d48b7f1be113de1d4834b07aa13dc3f547e5886a1f94174475d89860ffc847875d019d13f634d90c484ab403c101834b02e24c7412a84f70c8a191c1b044f7a01e41b410181710af23fdca53947d25524c745b384f709fa1a3411384372495033608d80cc8cd7014c9dd443d929a08c4490417587520d2c954843d201e41b410183a906964e84a538579255205d427b84fd0cd645ca5b2c3372941222e3f48fed11152ba600d8eba91174a3c6ba469d820e0fe45db45df87924c4c5e644bb8976177c34e90dd240a350482f8ff11b5a486c6a8469d898616041d48071010e297401d920525a61fac86f869d042e2b7c499812d1116014c7f88667148e2f64389488b943a373a34ec69d07524b4c3f987770f8f130ca5a469d9c0a417c7f880bd243639b22efc4bb16ca177c26492051c52417c7dd921b1d225664ad345df810e01c41e685df1906075c68283890086282c26484d91465177e2c085df17de142496f868b271607a410b869d25be085c3e3833709920ea41e888578fe61ddca1e47c7a8be33fa34ec3cd1d5a3af426483370d3a393490d84d91dc251142088ae92222252a34ec10d0d3a05b43e387748977215c26184bb111648140468db707b219a43f5488b90ae0ea4445945f25a632cc3f5900f16d9222e9738ca68977222c90284bb0119286e13283ff019d12ee1d492d30fe61ddc3f687e30fd61d5486f84c30b1a04741ff84bb019e456c21893f708720994896488b87524b4c3f5900f11160234a2f8b7d1a51)) (q (ReplayFast.packedGroup 6 0x4e8c132885b0f31100e3f490be87fb470439b425587522d320c4c189159209545608f4f023a210c3f48fed0fd641b41d483fd080646e46e88af31fee37142798211205a119603d88168807130c42187e90f9e3fb43f888070a860f347308dc300a64a243338e6b1fe632649b98e63027a3974111851908160f24990839f09461b143698e650d261bea1fec8430fd641b42a183cd06be333c66c92271fed0c6679d93211e61095656488430fe220e40c483a9042a2b0434e8afd1ba652346e14189959224cc0c48ac104aa394c72294551b81095642187eb0eaa1dec01d81c316161fa43e783a9057e370c12a8dd0857f210c3f487cf1fda1fac8368543079a014c944936723723264735888b1cc6088c28c8e5d04062c5c31441899e9e210c3f5906d0312336466684fb1fee27020c4cf4f07520d2c21d818919d22bc466e418990861fac3b0919f18be0c641a583a916ce19d408a838b0176010c3f8872921221dec3aa90df03860624261946d07f20ff4201938b09e652fc2a7854d0c821474300857f0f7a119415f49339592210c3f48fed160a2b044998dc123723912499c03b10861fa47f687eb0ef61d5401c81c316162ebc10b84c30386210c3f5877b21be0ea457e8dc303d60e5c9638dd309e616044994afd898601c442187e91fda1fac86f808700a64a248dc8e6b1cc62f2c72e858115f92ebe6e291b91ca92c167a788430fd61dec2a183cd06be2c1466680390386333c0f59227258d2c2e01c812903fe099451a8188960b3d3c5828ff1196d2c1642187eb0ec204541c5834b075202ec021858d0fe21ca4848877b0eaa437c0e18189098651b41fc83fd08064e2c27994bf0a9e1534320851d0afd06260ff826503112b26045835f01592b061d48b0507a51d8e9138bd28e4f515472d4113822602ec041817105761c9c3b19164952f0ae481d4a2f998e485c6f24a03a1224e8a25dc4bb27e5268626181f89333080c0ff839292ab2c3c03d8a408b2f0f244aa4529a3c24d5a287c3c9145d13f622883a4897742cc86a40c984822a5a056c22f015a03249b64365962a268218ec22f015a4374064c0c909fa0c742618717109e014c61383a917c656a47b88f02863b032427e83a906964b4c3f5831d084a37d42bc8b6709750c761d492d30fda41bc2db83650a1e0d2c1d487eb0af22d9c0be8f71063a165c681450fa25e33da1b2c50f27160fe40be8528863b1fac2bc906d1fee529c0f886990fd21f3c3f5900f063a0d92064c4fd133203242128a0281930324501d4551e4d0326287938b07f203224ccc4fd1c52143c9c583f9084a03260be83a90cd60f4c3f587ed0fe641b43aa87e30eee529c4cc84c90176042421880c9292205b24ccc9992b520ea41e987f30eee4b9c67f89d1899252d24ccd2e719a519ae9738cf289fb13f4335871707521a7496987e91fda46e479a488ba3723982335c66b11163f0a4cbc0ef04b5222e0298e6b1f76486c52d8e911f8e05042668f728cd71e142128d1d099219ac1ec44fd875213f44458e390d3b16049078513237e1a74972488b89860ea43c283d10fda41bc4cb44fd9c561e1471440ad845e02b427e936c902f0074131875c89fb1c5c27e8053102e130c613888b27521fac3f490df20da3fb49478e5f2b5207e4781488b87523a84ad48f711edd205e27e8fc5102e2f647484817ab5210f47ae44fd87520d2c71d8e29289212ee26192d31b9e1facad490df20da38140fcc4fd03f210fa14fd4551e5502b611783a9053e02b46d28db71a82222c96940ad815a36ec6d384bb1a8502b61e680ac853f205c38b829f1faa311c71c429f89860ea41a5920f0a2646fc08383f9211e4b4c3a887eb053e266462383f9020e373c0968bcf1c09266671d91b91e6d265e212912f198d205e38b8e2928123f1238bc3cd084a02ca382d4a51be91bc66d68daf240a32c2323c43910bd165ead48cd689fb1a6c38284fc8a5313241d483d10fd6437c21f87ed0fc60474949875d0de210c215bca9307250a7e86f920f020e2d9c21d857108ce1a2c972425785260a340a990ae845f05cc9b640ada40a02b20b9c29f079a05cc2db822f056e05d42cb80b320be095c54c8f2e84af0e149538c4309e60fe49aa87e91fda3fcc3e78c9903524dcc20786470fda1f8c3f5906d0992014c040834b040616542cd85750aee14a440b803904ae10c4311875e8b2f0ea404684c920be4d543f487ed1fda41bcad392af1c9e4e1c67292a709e64e842b34175856e08bc2db83a90b2e13241e887eb0fd21f3c52e87171c622ecc5d7841106c205d46fa471789920ea41c292a7188613cc1fc871709924e846f94597845e02342648597070a310c1fc8de10e2f1044501459789920ea41e887ed20de44bc65b42b7845e021c03883cd056e165c82f880b1f9a323459d92bd1a460e149538c430a020fe42028039227a18844ce90d11d360e940978717132d202e82f84c900864b2442b80bc8e2f204c9ff82c709be1b3c57c4597811a1c5c82f8eea856f08bc2cb82b71c72010c11792c91c623814208880b1b9e04bc2269199080e511408d826504e2266215bc22f0b2e517c38b8b3b099201c41e68e331772331c2088385254e310c280866f080a51146e88621160624d4097866509be11dca2589d1056e269c3718b0b15922c2408d912c8e2f) (q (ReplayFast.packedGroup 6 0x53e279814e854b0a94045835f015a210c3f487cf193214640c4858d00a64c4411193d51fda0ba43f890910fd641b42a18443079a515418c8f2b1e4a081ca5593210a8e053a152d4550cd606261528a5d0752130c1e887f30eee08cc0c4811d063a144c10a846523d50c76ad487c707250a96045835f04660a9405688430fd6437c83689a103120c6408e88430fd6437c83689a10fda1f8cad484c302fa0ea41a58deb17222e345e98af1294e13e427a843708721174300872b0eba382c2184319846656a4045835f015a210c3f487cf1fda10942c683a9079a0ba402980a101464a1c64c93d528aa02f409e822308161464783845326420f244e142a586be022c18e88430fd6437c83689a104660624ad48543079a556c3b18cec846705cc11982a506322b2401c81c3008613347158aa51c0207fc13293f3023613de3cc877b146a2b62266c1c300724b446f843198466377c152c319054a2b2411981730752297496987eb0eaa1dec266817300862a941d492d30fe242443f5900f21be070c9f9811d263e02f490d8e09188237aa266c0430386047401c8b0b072604b46848df703d24b1c279902d00f601e4467431984662b24152817307524b4c3f590df06321fc441c8de70a3e4dac6eb43199bca047490d931f1bc10a9656482a509f6130c42187eb0406047426642a5959208cc1528dd715c2379a152c2a50b6e210c3f5906d02e6130c86f81f907520d2c5c08b851bae376408e8957010a15e457881f1294e04b427984f909ea13dc2948439086e40b46f48de10ebe01e436988650d922392152c35f25ce150c1e6876319b90a7e018922884670d7c04580ad053e0c6415282330b8e014c97f8f4f1086070c68f87f116e642449f98f608467150c1af8fc9156a08cc79442a586320a7c0b9872516da486c15245c786320a7c045835f015a05cc77287251dc2486c9448ee686330a7c02981730752199c9698e6b027a1fa43e78c9926e614641af808b015a1fc43f48fed1fe6197c848831900a64bfc021822903864fcc79d8aa51e0d0c661af808b015a1fc43f48fed1fe6102c32f909100a64bfc08e82230086150c1e6822903864fcc18c921b154a02f218cc0b307263cc418c812d08a60f243e284a300f6171c4be465f80a64bfc32f82291d69197e1148bb724363aba2a5c571088b080c314429f81160d7c056805325fe111414f808b06be02b402988430fd641b4735817316fa080c27d870b0c5215c48c68f24888b210c3f5906d21be014c97f8e6b02e626842618445020e04b4a2a865f0a96080c27d84cc8cbf02f48c68ea70f2a15c43144445879a1114059454ba8aa3ad2222c8430fd6014c56385190fda1f8c68481e90986047422284f3099b0ffca27444580860d7481683f900f6152c21842bf8e4636020b9c443099a0afca06865f1b8a110c15f940d099a197c22281728cbf110c26682bf281a1a740b983a907a61fc484882072956110c3f5906d25ce13343f987770cbe0afca0687e90f9e021c0299455251239ac64c864b0a8e16542b893091cc50afe22183a902e60f4c3f9877725ce133432f87eb20da0afc6e08dc30d3f080c5ab42bf82e60ea41e987f30eee133422192e70cbe1634a2a82bf1c89197e1af808b045e503432f842513a239b232fc9d119a113360b992e707520f4c3f987770fd23fb43f587610b1a110c34195a70d3e150c32f940d0df6133405e8109079a1324ab2816d027a2c5426887cd0bea254403c8b0e8df7150c1e6835f257613cc5e98cb88cbf0ea41e987eb20da1d8434187e91fda569c34f877b00e2133415bc6fb0086021c38b8a6d03d2197c2bc8ff7068618a42798de7170e0ada32fcdd70c52197c2b893091bf11c5e6ec8deb0f2a2d5a37dcde1040600e427d81c3258e37ca34fc35f011608bca06869f084a1334702469f86be022c117940d25ce133438b8d028ceb0724a554445a8aa395215bd04f06b905ce2218173281a0d0415b4173888a05cc86a87e91fda222c6e8417386be022c0b9804308864b2433a869d9526371233ac443010e014c9448e6b0c96560c5498e708c972a4c05e45b5a1ea52d22bfc2291cc511162218445068250341c983a909924ca45b24341a81a010c1e6920f237e144c10a823908f211ec8d286490c960d042da85810e361c5c2fc444588862f64222866f021202ec6f28e330072111c26490d50fd61fcc3aa87772a5e48940b6839307f20cfc09994af1c8111161af808b02e6110c33780432592021c22244cd8992435487a8b64888b042405d83a9099a1114ac184c921aa1fcc3bb94b51c1237642a7c51f072111166f08445017913366eb8deb038607fc1328b2f21a9131e28f8b48888b070c2a744438312133422187271b95110e045835f015a133442187e91fda0624ad38df110861fa47f695a717522e943f987770fda1f8c3f5906d00860ea41a58af117a6529c222844309e613e427a835d0f960fe442e84c9098e2d9434f44cd81160d7c056807100860624043857f17aa3a4c6e580531cd64a247478e950e26296c1ae8e9707f242fc26686550fda1f8c218457f94ba06240848bd90afe38ac8df91eb0a2608541fc807b003a43541318b8f0fd515fe045835f015a06245ec83a91c56377c6f881c303d60e5c716854f1c02220471790bf067e42d22a7c1eb0072) (ReplayFast.packedGroup 6 0x3f469842558d3a329490d82548d3b028469d83c31a7a2d745ad8581023a0e0c04e88ab0a2219ec09b840907de21ec1d2467b81124a041d2466b8fc61dc2334c19f09da291232fd3130d79177e19b95af0e69171e0f681ff1d55168e0f68f18863307a41af85a30cbe018418c8d431c7238ac6f28a2f1a122664398812d0eaa03f46e843198b0207a418c80871a12010c8d580b30786178c80883a526a64c3c50786010a0619ec7ac85df0c4247bc2e3465f8b46028432f8d43198e199e0548e208cbf07a4050835f0b020c64043865f0786178c80880a9074a4d4c9878a0f0c0232dc59e92b523de07fc65d465f9bba07ac6f7444f810e3db4287844f0e261884303938a86330c6469946579aba07ac6b745a383d2168c03080b30b0a350c71c8e2b1a1200c4083879f0e6a43949fb8e410bd2039c17484bf1c66194e2698950852b0a540d04601851240c419745c788aa04e22d1c1e90142168c2e38585198d171ead080a91a85168e0f48d3b197e38842c18d0923d6144c2c0807b2aa24b922c2c5132021160e6f781ed0029159e2c08213130514a637a8ff284c31cf4807826089ff07bcac744fd824e471a27cc1ef1be10b862c982e1287913c682f8dac899b10443c444c780f225420dfc5e1037d11968a9804506ba13c496c445da37235da221cae11a6910be20291be87d7006c9bb43d38b0a13f21e8c58309e10f3e1f9841a873723f403d893a872f0ffc218419b8cae194c0cd43439a9a04dc43d431d827a538218cc1eb1a690be61e484a3073e177215bc7cd09c604f42058de3255d095693c8d3e845f099409280ce844f2534334874883f741b486f869b28e604a4abb40a181424db20c4ca6502eb08744494173825e1134a6b84810b46423494b40ada21a43aa050c0ad02e604bc68481e9008605d4050844d07520f340c4920f23324b240598407240a09c41cd82f903f637ac70483971bb107ee1d483cd0236089c2638e3503f6379a113cdf31bae07ee1138254831302b40b9812f1a1207a40ba80a1075229740c4940d084a07ec6fb8e391c7e131c1c941fb82ea02841d483d30fe21fcc848877703f61324a5a8deb068638220fdce3b0e0a38120c4c35f015a05cc0978d0903d2022c1d4822f0312379471f83971bed06260568173025e34240f4818905a20c6418e4189815a210c3f987770fd61dec8368173025e34240f48acf05f2274415b4175814202b40b9812f14ba05d4a06920f084a07ec2648857281a2e4c0c480bc83f712dc0fd83d90fe61ddc1e794b507250f3e25b83d90fe61ddca5a8b8d1bd62e441e741fb896e38142da935882eb0d7c0568173025e34240f48043014205d40fd921b25920be432541fb86be028405681750a8605cc0978d0903d2010c567808704360b4418c831d177207ec719431d815a05cc56788430fd641b43bd82b686330ea425b83d90fd61fa43f6877b0f9e1f8c18c8de51bee10440e1803906c254d42174319896e0f643f687e30fd21f3c3f5877b0752530c208800b00020d8421785450a924e840c28dd685f312dc1ec87f30eee1fb43f187e90f9e1fac3bd83a929861044a5a800b00020d8421793c31bb10ba693c8cc684ab09944cd42278bf216a473440d388ee2fba050c0d3015a05cc09780a1241e1634045835f00864b243b292892af62a4c78340d3814205cc056921b101502861138543015a034ca0680a1072605cc09783cd2512095411d85f51e76046c114899084ab02b40b9812f14ba0d7c069940d01420e4c19b822700a639ac2a1803b013607a422683cd04aa046c17483450bf6268a12acf31045230aa0c4d153281a2b3c22680870311089e05680d3281a02841c98173025e2974113823b02360954114898f00f2234a12ad4091e75089e52e80d30142089c056825502e50ba62718e6901be4a5a152c74f045256fa12ad40d159e1134043842522a6324c0c442278e4a55ec79840a1815a05cc09780d3281a113405084ff027a04047ec92870816210c3f9877700a64bfc7359455044e127425184a5079208cea5a8f06844f274405e4189a46e413c5a240a1815a29740298e6b02e604bc0698acf089a0ea4a2a91d507a61fa47f680a1027a03fc05f8087084a454c60b8f371e923cba069c0ad14ba034c1af808b045e05cc097803b013607a402992891cd6062477b81c304aa3cea0c4c543025e026c0f48acf010e089c0e1825504363cc460d9309209e161c0c4422797fa3bac0fdd309209e161c10d818986ba498424740d3815a29740b9812f089a0d7c045822f09fe04f407f80b710861fc484887eb0eaa04043f4803b013651540f4821b0ace0be401c81c3091e09441fc815b018d02b606980ad0886062411995a903f638ac289821523d601ec9c68df11c0200740f6833705fa240a0fdc44301a608ccad483a900a607ec28991bf042a47ac907807b020e03bc00e91ed0c7e09b4204827b08aa2e64082813d2ac602820fdc443046656a4056818907260cdc79481c7a37208a40f6941281a72b242a180ad0886062411983cd06be56a48a68d1d07263ca402690eb039207b45018736815b110c11995a9054a022c1af80ad0312210c3f487cf0fe242443f590f120da0ea41a58ba9174a38046f8811b066e52ac4168af1294e2f4c113822503f6071c31384f50a8e2b1c1b080d307d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113e3f890911ada0ce60f593e885f30ae480242698caa24f2111c2710c7e14449ba4169842609a2094c399252e16b2033c0a10b0204a40588087241e1e1410a8041020e019ca058a6d2612564c00a81691d0a3a3425c8a171b9105a609480b10f0a019c020821514da564c1a280a1162a00542c080872612502c0b48e1d02aa160c0a289c882d3055405095a702821d344e490e503da05a478d412984460be405081290672486c6ee844f089a34ec097921b1c3a37741af803b154a00541328337023612f44ca8ab308424ed225ec2710c7e1ac4241444f814232fc95c8e1c88171f6439c91c4867302cc09482f90142160419c808700764c2496480151b9238746f78343896643fa19cc0a11a750c66872911482530be4050812924360ce418c8af5014249e46784339a436028482f8ed71b3200eca0581e91e36175c9028faa825304a405943199a262aac76b412985f2028418c803b25920054094814b255e1d3440685c706860ce440d83951e1104a605082f9063200ec96480150b02021c9848ed71d0a07fc0948141021a1d2478d8761201e290a1a1ca871cb10c6602983b5014235749028d9b03860c646b7416982d23c8a19cc3391c950cee10b9420867303ec75541c780a6071a17cc08b01610bae7b588b4854b03942104223844602ca12dc0bb254244148234223a40a019a0e3d4df23b504a602980a12446569c74241138b0246ac2d785b30bc2197a033c113014204a47d1806700a60ed40508f1927561d243b080430b02071c00a85a30bae3b5428991bf042a260c97280ef2356178435e41c7808631a46338581042e2a948d58e83089e1a0c7d04113814204a403381131e32066608c91c68253019c02983b50b1a02840948223054a010c19d8199002a483c0e381388447028427e8f1c833302340cc8f1c838f041c90d82eb1f55066605083b500a6010c19d85df002904a60cc822300ce02840e3825b002a171c19c80a10252175c7918a5b05f10ce6050921b0bae417c78d425b8086160410b91ab04b60ce20e3c04300a60ed42c080a1068614448d5938b042e18dc00a85ad0bc2071a19cc1c3008602844408aa508161d3c84885d70671102e0508ff323724cf4607840a8687010c5548bed1d56113c9d582291dae1d3432890e51c962a941a1801484b7014c1da80a103d2171c6848015025a096c0f58c0f181a102e22782f884b72b4c725419980ce044c05084fd1d620ffc78d8a5b24363c8c72c84bd0331088e2c091eb0a2646fc111920f042a4b944c185e1016601ec077825b00390be60508e591d823c6a111c0670142044c32b8015040a04ac8e380910e861cec4038fed0f9e3fcc95793731932088c09e840b0a323d8c78d8a5b05f23c8c36286971ac5195e8f5835f0712019c08991bf0a26160405082130d5a16cca2e868b0cae05dc050860713f213f4791865514ea29fc540854713e5195e8df83f903de3c8c25e812720324c5a2efc1ff275608a40b887490e9a403c87281e105763a1c90d8fab0687052c25693ae86772a945698e8680cf028470f83430b1a019c04585810142386c19d8ddd006e08040e1940323be1d0c65f87810bbe37746f792c709e61fba2efce252476195458f807b14910cee2c08513237e159c4c185ad07f200540f4868b025602443a09017231e0cec23443438bc2163403380a10685177609088988687386c71284bd1d624cfc19dce1d08761b2219cd34b1e450a56547867105290c6611481eb0675071e0508edf1d560ce40e342eb895a285a152c2a501550ba62b391a9237d057e818815e854b019c0898383013a22ac2f183c30b0214449a984090c3e0fbc33d83430749068e380930c8227068c0508d9b195a07240188112834702846cd80a103460c6400a82a51add04a60e18129128a0ce487982ea854b014c1da93ab0e961f4c05082a51ec60ce417443198346028418c8d5d1ade175e0e18053076a4fb218cc2130631068e05081a303d2028432b831981421ab46d08581007e46ac6cb8053076a47ac28991bf0b6605dc20486071ade1a2c1f783ed13f212f432a93ab0e9e1d2c40387d30df23d8c3628d990792128c46585dc82274d44089872e85d3368452d8d98854b014c1da8255854a4eaa0d1c01503da35ba0afd0590bad044e7f691b91add019e18c81131a8638ac71c8255198e0724018804d00ce1cd4872873721221cc43aa80a11c4204749a58e4101ce0ba425f94b501fa068c71993e10726374419984d3025a057a12ac0a10ccd044e12a86f50bbe1c1404680a9198a00cc02680430b02021c1e183a506be3d6421985e326a60d2c3858717042e373c70281131be9177e37a80a90e0a075c0218581010e0f0c1d2835f1eb210cc2f193530e16085c38b81390bbe0d2c6ef8cc11c0237c43928dca8bbf1c1405485df03861c8a392c039009a044a391c7db12ea0f8c25f89768e2f021c1d284550cf64e2c9ca85ac8bbf32dc6ec811d009a177c875470b878616042f19353010e4044684930f141e1c4c33d860123de04e2382c2150b091bd605086f51c3d1bee15693368deb386c08e83ff097e19ac71285e111020054a5a83370ede51bc3aa868b019e4c3c13282151bb919ae25f811d0caa4fdc33583968d93486c6e4469d964e0f8c58f42559a7a350434e8ca500621e7c398875504aa) (ReplayFast.packedGroup 6 0x7c40a089ce89db3eb47d58ed709f6070c2cf8d13006613b22cfcfab1dae070c7d084bf12a913b63c18f1a84f73b4c4268d92839f1b8c594827b039e1b943318b2689af14442d6427b8dc62caca59905704f5073e37181cf04f709ec37944b9823204746d44115823236a408a8d52896b08ac0f7826121c511960a58dee87d7461436d868107490f461148a9c875304cc10b8c4501650e9e1a28b1515d90e5e11582fe87130c6c78d42ff8af60bfc62043159bb2380452c8dea861308a47994303a41208ba17fc83b0b7d0bd6483890a85d31a1c17486f70dde2cd2174c68715f61bac57b42c98cae0b2404483a484f71b8436d827b0c0a197216ac39920390a8e25f8396851b150c5624275888e288a12fc64f0c49094e376865880cf19b403342378752261a0ecc7ab05a906b61818a94834314141e84177852e094a0b4c39f0b3d015e02b81ac825709d49e0411386f2208a064c291019103ee03382a30f0a02c2064c28d046e2b5a033c2a300ce17843748581044202c2033c70105460324033920f060a0d12033c2a323d6144c02280c90e02019c07d86b72b06414c0bb811281f704ac1514067854647ac2898045237e019c36487010192097c2c081690d461adc23d930720a605dc00e85a901f606da0bbca4d055a0c5207dc3a70e2e19a407d8f7d2a7a363a0b4c0670d920a8c28980c90e4a1c040ec85a9034205dc1a285a923d6144c0b482ff062a00720d0c513008a414c00e81a1055a04445478671248d076617485670c2a19dc526853f0e45044e013819e81930a8c064921b237e47aca2e80450dd2019c36487250e0207648a686b72b0611dc81a82f50b5201ec08942f5914e3a0478b81170576228a0ecc2a3019204ae1e480670d9247ac02286e90e4a1c0409585a9022601ec1c4412b8b020ba4094c6150cee3da2089c3c90b0200740ce8639146e009c0bc83d317910446140829103b1032615180c90d9247ac03d914c81931ba403386c90e4a1c041518581025216a400e91bf2b2a13b408880c9132e483a088c6a30d6e2a6c23240c98546019c3648701025216a4aca80270dd2011400e883f0192044c38b812b0b9a135c7d4952081930a8c38081290b52565401391bf0dd2007441f86390b020c2417a84d71f5210241f78ec720fe0e942e780c9131229ec41081108193520c0648a2482531ba403386c90e020a8c2c08567130607a411084b9044246fca2e898303d218dc02286bd08e211ec23b85d9114e0e9407d920704f64c343439511024a12d207dc22107d619a409480fb1e8d1af635e84d71f5219dc343472580e231221c4c6c9071247ac15144b99f06365470c8f170452419425c40fb824a36346b68d3901f6352a380c2a30b021c0405847178e2e35f40f78efa8e4721042ea471783da08146b6412b9b2a283409544b59b1a12d46c4412b9f063e346ca8f95022e04ac1d5953c8643106c4a1424386421c5c4428243110d1c5e1238245111d0c864488889048222720dbc321036d1c2e0a5950e8d931b240594169855a05a2380c51325c91ba628982a28bb326d44dd86f71345044608881191aa9073e5958b290dd22bb20c5c3c700b2176401e807d2196062c07281ce8053006c01446f995663f8237ac3f500551b268e482a28d63268c4be82451321176632792aa836f06dc11b85d88d5b479c07f468796562c9c3768aec8ccf25f44dc89ba8cbf494c72446578d0e2e62328c3f9023a0f5a2efcfd9285e2e62151c2a30165175e6c18a3889fb52241ec42a3854602c4ab684fc8b071dbc3b687611fda4cca191c3af02960c8a27ec087007613f41e383790f26282a27ec581010e454458c805928b60de41f7805d219511660138458854748141514365897e0692151c06705460d947648e0d1e163df411484fd1cea160c6c4803b11024b247c18f79067e132c3d2458380ce3df40e187ba89fb070c033844f0f7636221b2c06709fa0d946ed8e490bae3aa21b2c2a300ce0d947098ded0992070c0f583d90fd61fc439e909128064d2c69c88811c310d9627e82a300ce177c1b28583007607ac96484c91e1a25fc72b45df9cf63c442ebc141045255a49ad45838546019c0e183650076085c44092c9099213844f6807b14e113f61518067089e13f46ad8ddb1d5213241ec81ef0452419227ec067089e160c27e8d39099221422c1c20103d635b227ec3af089e019c27e8d8f006e48ba27ec44f00ce0d92227c03b15490d960e183af09920f64627844e8547019c2d983651d92383400a8f0b1efa0cdc0e18171045209243cc87970ef6403c7f682a329590d9603385b306ca13f46ed8eb91c924afc75444fd80ce160c03385b306ca13f47a38e7b1e220cdc086822926d113f626481c307b21fc484893f309f916ce2d98eb903da3aa22d9c1ff03d63bea1b2c0670b0246344c383651bb63ae47548ecd066e168e114814b28290d960338581016246344c383650b0737f470984bb838612ea1b2c581231a019c1118583089a04bc8cc83651e8e3c447c78265023608a40a589651316035c46a436580ce0d9408d8efb017a070c114896e86cb13241b285e1037e0d444d64365868a137c1b2458380ce160c7c38f8f023a0ffc1eb458389920f6403387f1212216d427ecefb03860ce225cd3591f29017602e81d5a066381c0ea827f0839)) (q (ReplayFast.packedGroup 6 0x189e02c83f107da2a2c0154605a75e18122cfcd150b3e551c7d981c90966411c39887350eaa439431394b71f49189e01883ff244a52d47448605ab520e4a2cfd2791efd163e6208f1e88cb072439995aa80bf017c015439b8392167a15ac03f1886181c49342af8c1227c211ac23501650aa62c782b4846b02c415780b5046a16e41548bff06f2016402180870cb21b940c681930056381c5ee82db29de432c4fa42a989b212cc23281e904221af400a8e1b0772181211ac0b1055e02d41549445008608d432c84070dca02641cd835100f619d431386c9281a005419b811b13461ed4333462789f64dba1cdc0430552511411a86590dca026481684f30cae0e6ca068015023626b21cdd02d008619643728099080e145c272839b163650743308ae90ef21b0c38588f0873706ec03b839a846b136431384b3117a10d4592865d077246bc0a58f7d2672278400a81552b523c2c33484fb0469181670d86051e310aa633a82a90cb2010c3728c4300f201ec365940d002a046c36d46e5a8161c2c0aa89ce8db7026447046cb8d92070c47e46c99d92417c6ee446594f2081c0f8801508ca56a40aa89e08d7b084404c8015024626d2343c379016a1a0626c867789662c3a33acf7d20be387a32bcf7d0cae387a154c4d90552129c1ff8b228553136415484b32a2a2542336c76f0ee21d5483788528c4b0cdc3d742af855e02ca2aac11b27050abe05a80b10c4a19d41c2803f084a2c64816866d0a6653bc2aa8e07010e052c11d8b2d05b61de415788008cdb0e146218059205a1094336467580b22c641c284251bba388c1db867529de14641c88dee8ceb310c816866d810e00fc5ee90330056015c596464b8ef241c2312c3850162310c21280b5288a192c26c8627094e2c9433482030c4919762088e0c8c4b129c45e8435205a13cc31283b9046a1972334c4111d91197627986571e15192e1c280b1188602d4a22902d09e6109404386590c9619741dc86571d92052c7858229246651f232ec4050a1a14047128b9f1746383420884b3229e107c1d88b250ed21b3c3508af908f237244d982c728c119660f48207039a0052325c64b09e6195c7648f8102964564785465780a6052c91187490e9a41b4406944d1e11192e7068e23082208ec5488aae8c4f13641544625886a40b42798e0d06960ec411a8dee8bc350645aa4553870a1784703945b206653bc2a992a68bc31594953438980da50c2154cf79096654b2153c62b0c462b420e8c2a9054e01f205ac0b103a202d41c48fcd0bc202847c885b90c4a3ef4a06864a8c4b38cc1d784c31fe24b4c74d87f32b521ddc9f180bc8c0b0cdc2bc822904aa20b400594e70f310e2605a80b103a218141c484c90c4a0f643f987770c4e5034a5a80bc8c4f0f643f8909109b2189c53c81f1270233d2313c099042226d405e81230cea3462312c1d70c4a039c47e46258392070c6724615a2da016431d90cb0d96176602c903307ea065c7034389810e0e2473784c906f22c3c26c85d9281a29cc08d80bc871302841c44605816a074471884c9109e3cba2f0d3811a45173601f892689eb081c05e430786ee14c41e38ee914010be6077825e83a302c405a82f909ea0c1c71983af03a2348c02492ef1a4507467198b191fa208c41bf803b09921734775940d03a202f42ad8337154e1efc57245cd9c663f4411885cd0b9e02f22e6ca6d03d217322e7d40f0f3a52d22e6ce331fa208c40998f31047631048ac89912036056ca6d4307816a13d417c80b10166176458c8425254e13cc2e685cf060d17660f48207039a02f22e7c2030b9a1324101884f1eb63cca2e6cff91c6913d605a80a11f220e2670880a128aa3c3a17cc0b3016a0be41bf84d909922c3a183ceed17e2218217cc0a11f0a3e4470884c3109e3c3a171c4f304063d6a08fc23b156102d617c80b51f5a0b8c1838faf09ea344c1c48ed7281a02f407382070236047a27ac425070a3ebc70e83bb04623eb476b820318863c6c11d8a99248624747bd851909db01b48198370860f13d405942e39b3208242768ed728060c1c3a18faf2106498c27982e289db551c16b8f7b249a344a183c03728061cfc8378e1d060e56446894307860e387205ac2f91f5a13b405a4469a4b211a2276c4ed1f42136407384bf12a116fea3a8737224d13b62128ed704064a9c27984f509da3eba27ac4251dae2c647bd8e1d15323c6a183cb191ef6292c78d40b585f202d47d08d991f5a08248b5874321063eb478d8ff709e64a9a17cc3071f5602c427a8fad017a0be470e45a9839208a42cfd0f704990be678d8337040e15e411491a3049e03e409e87991d0a403c17c93f489eb3eb4a068f1b1dae070c27a86e689db498c412901b18823c6a183c3071f423eb427680bd1f423eb478d8e1d066e081c158882f0f4250b2276c68b1f5613b476b820309f6166c412901b1dae3c6c1018579232613d61148e1c89db1a2c2cf8d99041245ac3a19083294e3c6a183c3071f5a3e8405e869b024626f4103938915050c1e26c830687f749944b843079f4213b47d68fab0b3e3eb46cc820922d61d0480b8743210604840be8c6b18da3c6c7fb94a70c4e13d434684bf136a29e425f82d106020bdc1838aed15ba2b3419a825d0f461edc396943307f651b22cfd5a91d0a084478d8e1d02aa) (q (ReplayFast.packedGroup 6 0x1fc441c87eb20da0eb40f88ff704564dac2a3948a80230eb42b9808307160d340a18010827f04fc0bb45d783ae175a1bbca01102a0dda3d5c0ef0812162c1f783a48e4f02844e88f4a89ff0eb45b584ff181519166ed831b1bd90d9e0b881eb2ad50b6680d82d8862b0724322426d817a0c5470442138e4e08c41148f3683bf1b4c0ef85d5073e0d9c8d0419f86923f7429e819f033a09f431f821304d91e96a0583f48c8b00c48f845c1817a52946f940f78c8619142e040f38576050407b874925aa002c00480f303cd1e8e79480fb1e551e861a28b15125d0dde3ee8a0106ee005c00f864f06ae413c18342e18ae613249d48f5b0fd61fcc836877705c112560a095648043310c09793f513d239a4971849500424dfa3c4c14121851e162088a2686070c0c85c4783875a532a337c64f0cdd1d961fc91be8ec72f7420e845501fd1d7e85e8a1c8ebb340c0468b4719ed18560a586148ea31e4c399c5110e650b265cc868505911d1e75791eb1e611cce8fe867a8d33006c1ac468da8da496491244679c2e03ec70a434f86ee40b42808c43010e2804183850f04bd0d362b9843b075a4ea47b287eb0fd20d3c1a690df22d2119c46486990d1a492218ec2b90639003621a800c8e5b28a4528472ba93a08c441787a11059179637185e5016912be42784ae8b1f02842c78f8884970de402c94ef0496516a340c56317fd0eae1d586808e4f37d41158e3a8e4708ec10e8a528e2f51d4450412584ca0494062470b814a1c0611482311af117ee41e8d0125850e5e36383968bf317ec07d85f88def070c96845eb8bd602321c6c0a11b260e347c546f58d4e4ffc12f864d29dd1bce1188ce68ddf08a4a3e46ed845208c479546eb8142383a374c2351e251b9ea4090888b1f383c1d7858e8dcb0db401186f48db70a248dd46cf81423e2a365c0a11b251b2601f920506f2516c5ff80590a2210241f68627073a0db235ec0372441075614781d48d0f1044a228b068d030ebca85423584620eec2bd81ef04c221243a48234814f1f643a880a68ceb3d04048466f8c9a0dc232ec39d09ca428a25bc0910e82439425994b4855312dc1544615828a32d22c1d4551d5112be0508d6c864712cc19144a986321d32191c3b90882043419144a18236235a191c58328ed09662508258850b0a1c142934885bb1d1c412800b29290aa616e83d8846b0004806423384524a7205ac0b5046a08cc61a82a90c2a00fc2548323014212bc62e8f9d0c0a3b4419c8f97070a2cec9538c430a021014337913d229e39f4350940b0436194609780dd058e4a940e843398142070c86a87f121223c4c19c8e148c0b503442b83928ad336446278ed0895318541548233016a08d42b484a901423e2476886051f2e0e143288c428c0b12dc0e184d9148201ec34044a981423e2425493570fe61ddc70a8ff10296181473e4569816a08d411982a9075602847c485691b2118561548233046a02846888f1327de3852191c0a124223642154c233186a02d411a80b1008602cc02c83792112516c191842516321854257855303a20aa206ec12f058e4fd4971830f01ba2cda154cb0f08f2342410d8477080a0b4411d86750552150c64e8f3b229e08a432e46758a862ee471f8df7229e08ac32ec66515122ae48968aba8c2b0de425b947a86470de4844945b0c7601640218087064616e477e940d0c2a04bc04c85d9142253bc865853c8c2b021c021945b06f2189c84480591a1206340c986150056381c5ee82db13ea53ba191c0870086516c1bc86271c064222154c231154d08ce05a8235075602c40598233055201c425b935901421fac3f487f30ef63fb43bb832305ae0e149538b3b0a02310c279840527421974301814b1cd60294005800121f63ae41018669a93e061232ed3590fe61ddc05084b70086021c53681e91bda302c78b8f5b266a052cab28621227a4ffc78a85711cae1b3c1638af907490c8e11a80b5046602c4154832326b21fcc3bb80a1096e180c308c84f0cb1180ea5a8dfc8647028425b8043281a29b40f486570aee13ec19145779bb6213c7544323a6b21fac3bd80a1096e0eac9d08ea91bda070c735803928ad0aa605980b505520e1434042a9846602cc0588235016a0aa426484d9098e0ad2154c4d9099222f445c832326b21fac83690df01420aa49f28f0d03f23bea191c0a10af2213c3d88e0e854f180c3084233816602c402180b5046a01641bc8bff28b613cc32e866905ae2c642a981d1075612bc1ea87f30eee1fa43ef87eb20da4e8415387951eb608ca153c45b05a229b40f48f5b0b3616546fc8c21183a0a9c1ca85770aea0c8c20694628cd3516c2028043010e4624737940d075612bc1ea87f30eee1fa47f68bff09e64e8430a823323ea3d6c1038dea8c2b516c5ff83790192185232ec68701651966a5a8efa85534d643f590df014212dc45e88b9013229e410381f11e1a3bec15487b08caf384c4278f10855308449f28a79020e0aa22cfc1c309f644a22c7c9711e1908d605a8235016202cc2c78f7f20be38822c7c59f1db638842dc8b191f6e47d43a4900f0b1d167e2cf86571efe12cc32c940d002a046c50b8e208cb3195c7bf8fa5235e388232bc4250086021c61a8c7717fe0de4a2d85151c4212cc313916d0812112ca0692a3002a3edca5a922b23e9) (ReplayFast.packedGroup 6 0x81c0e184c9216d0aa6a2d8bff1c0e141c04d401181420044125800705b60aa41a083ad09920f643f9877726f252d46be42a9800e004412582db099216cc1ec87eb0fe21fcc80790910eee180c154881f1d510b6e0388a5d007e4b2416d91530a2610bc27f886285b7297401f92c9240a0eb49bc827b9ab6363c1368d6c849701c452e9205000e00fc1e6837900b2212ca2d8bff239219bc20285032b3602c40eac0210136050e7038bbb29de0754125409b86f200fc13d809b2886036c13e853d0495026e02c94ef06da46ec1ce82da8023001c04d82e10022132486a86050fd636441308f128023001c1708143281a297416b809b26061fcc3bb84c90cae004432c41438136297417082d7075a4de46c781431ad90b8604d800705c20d9c1b18f9706723b421b1c00701360b841b3849507ea026c00382e106ce12541eb8362892b29740e681e91ff20d8e29c93030fd641b41b185831bb50d9e52e8071007e0e14953835707f210141b38c5d1da23854118914f099200e42e780cd072639f40e68133058e4eb40f48f13027a45621b3ca5d254e13cc1b383f59ff20f5e10182071d710d9e52e92a709e601c40e6836703d22ce44308b9a85c3026c1d6856907ae53e41708d5b09f6363a1ebca5d075a4a9c279856905c353e46ad82031ff1026e1e68a5d00e2001c01f837900b2212ca2d8bff0cde101c202809b05ae45b42fa80b1281a008405a86e3068a196c26f82e90a821b8436d94ee8043021c1e293130dca0e94342802081372974003945b17fe0f3403881f901620b84202837900b219bc8a7803f03a20e341c9821b013611ec23c838b099213b453c8acd05ca2ca21c6ca5d000e516c5ff83cd00e207e4058840506f20164337914f0a0204cc37a8813071613b43d884de8717021c425805906f200fc1e290a306da0e94933868525d200841fa42e1800e2974038837900b219bc5ff84f303f24db41b3838b075a2dfc1708dea87170b841d682dd0f2a3014430436794ba073409981e90aae204a1b1c4fb0716384a13dc02319fa2a2a0fccbff1cde1974ad9401380262d1a066d2250eb61252008c3d90fe220e41d6822b26d607c49d0854709f9001e06680110d9e033400880070dd5004ea3589d2800f004400380cd01423d0c7868aff21a9001e00880cd0dd61b3c06680110142001c0098d8b046a3c32009c0a114ba113c0094007819a00440508f89000e163c6c540078142001c76595a9002739dc0a08a1506e5001e0508c4d14ba05f4101800724c613cc95390a680230044066801303f216341e6827b075e4b4c3f987770e4d07e600980110b1a03341e681f904f7028423341f9819a130c1d780a103f20e343b2827a83f3028452e844f1fe239fa009c011019a07e400980a1098637f41ec87f121220b8ea528dec855305f42d991711df608c4a0741f989860eb400980a12a6e297469c83d9089e1fac5808dc680270eb400992d28023130c06680a10022385c7cd884f1e29004605084c3019a004470a83d900271fac3f487551fda52f48064011875a028426180cd275215cc3f587f10fd2437c8368761107216ec9b681f9055237f41718e13088a376c9f295a9020e371c21d801300210b8e0508a5d084a4a9c1718dda8553130c9d487eb20da437c0fc83ad01420d8c15481cf953e56a40e742a989864ea43f5906d21be07e41d6836306ce403c0508577071607a41548d08871715cc8b886291e210d9e0508a5d084a4a9c2798f5b03d234241b3812d04063ae21b3c2031c910aa62d9812d039f213c72b40cd86ce297490283cd23920e2c06692c1039e0aa47df8e2d1f8a3b9c0a581c30f461bb40f58f5085530d9c52e920523920e2c06683d7055238a4201cddf04da37c21ebca5d240a3eec770826d1e490eae0e8830c86cf0e2c06681cf1f923ef41e68e2b016247d42768fed080602d2136c1c306cd033626e8a5d28b60fe48e4838b079a02c406683ab14ba4814261803f07aa1fac3f890df212251b408e83d71dda3f3c74e81c3154a4fcc05e40cd89862974a2d83f907160eac1ea87eb21be51b41bc9089007e0f3405886810f0613cc8e4826d0b4e342408383d70fd6403c2d88aa5019916c67278c411cb903363f890910fd61dec3aa80bd0b82033457f8eae84db08ec45e8ab10b62041c0918adf046209b22d8c46b136a1a2c04c85b08f070e2caa944dd8716073c3c184c314ba0de41e683d501621fac62184ed21be0fe405a946d0dc613741d3811d07ae26d40968e9a8d030de4621902d00b2428c1b68bbb0f5d0e2e0e78a5d069a0e2c3408fc91b4e0eb426483d50fd609847944681839e0e2c34087b51e762adcac547b58d020eb4a9b4681871629741a684c9078a428c28c81cf1b760eb4a3c83d8817f02fc8a744c18d8a2d621c5c6c914b90b6e13e82da839f0f34058868107160eac2c68a5d06f20f348168c4309da13cc1fc80b50dc62a1426e83d51eb613043f5820320da53ac34581cf084a3b841548dde8d030f3434080b08f631b8c05a468187160eac2c68a5d06f20f348168c4309e60fe427680b5150a4e8479584c189821a4c97e81e90fd6342486f885489db29741bc8c43205a01641e685f50d02154427690a48f5f40cc852438b94ba4db41a6c37900b20f141b68419205a380c62142dd84520b747fb4143a606)))) (q (q (ReplayFast.packedGroup 6 0x8c46ad8d6909830cfc47c934487bf10141e0944509820f042a187b71b221bc420884b307bd1ede10187b71b1a2a646b947b7a4ea47d2260c23107762d8c6ad8b611aca3584029843d0c4215cc25984110ed2356435393c7098235221efc3df07ba2c920c8c5b70f6e34cc17c8d411a720ecc2a78d34829f070c101814f000206423dbc7b70b6e0be413d414f838608c4101814e8f6f4a24113808c8f6b133c4f447b19b5a339c6d747afa0da0a62339c4cf224a19cc4f447a5a0b6038c9fe47a38702027423193c1099e1544780423d847a126a2e3d4df1299001e00385c68f2b001c5484783800e4bca3bdc00729a51dde003931482cf001c0b34765800e2f423afc0071f6d1d5e0038fb48e8b001c63b4015800e0052393c0071b3d1c6e0038d9c8deb001c63d46f3800e2e82375c00718f91b860038c6e8db7001c5d146cf800e3eca365c0071db51a7e0038f7e8d0b001c78f4681800e3eb2334c0071b2d19760038fa48cb3001c7d14657800e3e82314c0071f5d18460038d168c0b001c7d34603800e3ee22e6c0071d0d17060038c0e8b6b001c72c45b3800e37222d8c0071d11167e0038e8a8b1f001c7254583800e3a122bec0071d0515de0038e8c8aeb001c73a4569800e3eaa2abc00718e5152e0038f188a8f001c7854541800e3c6a29cc0071e3914b60038f2289ff001c6f744fd800e3c82276c0071f0113760038f7a8993001c76444c3800e3df225dc0071ef112be0038c4a892b001c76b4467800e3b7a222c0071d5510be0038ed487eb001c76e43d9800e2fb21ebc0071c450f560038e1c879b001c70f43af800e37721d6c0071c350e760038b9c871b001c7064367800e32fa1b1c0071a750d060038e208673001c7124335877e021c5a78043157e0dd49cd863b0c9e008c20280e5083a133c1708f050b3a1d14273802d0be650348b688310da21a8409793fd20d62634330871a85f34f04a2d8bff1776139404d8e0685c708ac1cd42a98552329493e8d3885534a2418a8caa832f016401d808717fe0de415485070326065c7ee87a529dd053e0c8824d0016053c3cc42e1878a477216dcb4f157e010c9cd82c18c0e0be211ec23d093108de69e8da51b4e1bcc6c5422591560e0c04e94450fed07861718dfc839f050472b41a98246286a008c44d002103160b1875b0189062e0058001029f1dec2cf40d987fe10fa050c1e9039a1e52038c82d1bfe1e5a008c12f0901001e9e680a1029e036400883cd14ba01c400380fb0b6e350c0668466829f036400880070b6e0f34170846681b329740a793cd14ba13240c581a901b20e149538c4309e60fe400880a11bda3fdc9d0811d143220aa06cc1a9014213240088e13210e1fac3f890df20da4244394916f1bfa03646ed95a90ebe371a06cc0a10022001c2db820309f6070c34f8445216e09342a68575066a03620d4c0a10022383c52e80a1099200440388007173606a41c292a720ba13cc11b93a11bd906a605080111c260f643f587f320da1ddc0d48ddb281a180a0d4c01101421a7c6f6413f9fd6406c84191030eee4a748ce94a7019e05b4112813e81b306a406c852c831700440508d3880232974008814f879a001c03882e1016203361e390a30a6a01641bc90cb163200fc043902d1886097c313850f2066506c0c54011879a02c400883cd000e03ec05080cd1f12053c0e78ed12b523fc473e41cf829e0b4400883cd0142001c07d80cd1f12316c62b83af25a63fc43f587f10fd239f480790911fda04b46848f1303d208a40b893ab049e50448c981e1066a013c2be82c0829f00441e680a1000e03ec0668f8909920e4c2da93ce819b0f3452e84c90022001c07d80a118ba01c401f86051da20ce47cb838516764a9c621905d0a020fe42028039227a03348a78e7d2816053c9ff8650829f0f3400380fb043500463ab8007002229741e390a30a6a0b8402c83790cde2c64038803f26da021c8168c430a2a189c20f8408802302841d784c906c60b440088367281a213c1ea87eb21be073c50e8f0c80230d8c1b384c9075e00441ea87f30eee1fa47f687eb0ef6028452e884f0aee3c3c101814b2446029400580010b3e195c95384f30cd1004626480a1075e001c52e82db109e0f547f887eb20da15dc10180111cae4a9c0a7918c8023004432b854b23190b6e26480a1109e3c341d783d50fd641b4427808701420f3400380fb14ba0734984834103d215dc2b883850c520b6a1b3c4c9095d0d8e26483af07aa1fcc3bb84c9014218421a0c0a100e2001c82e884f18150b860038a5d078e428c29a8b1906f20f3407d85cc85b707e4788424b82323d12010cb1903f1004672b869f1cf5001e9e68021049629749028011000e00fc3658341259202847a58f9909763b4a010d3cd05b6004400382e1281a008436542e185b60e3400880a11f36132478a884f1c2d0b6e16d82e10043001c52e82d7079a01c401f837900b2212ca2d8bff055219bc2028193177602c48b6940b29de021c01085d885c3004439390f521a90b6e52e82db007e0e141ab83f900220b846f383631c110b8652e82db007e0e141ab83f900220d9c1d7836305c10d9e1d78a5d254e13cc008839305ba3c1a1b1c4c90236099406791030ee252d2170cec5099216d41ea42db94ba00440fc80a11e963e6c7cc8ed3066e) (ReplayFast.packedGroup 6 0x52c40d80150d021a7c9ff838a809f150c59d92a709e614041c28c4307f2101411883bb0142013c00a813300e2053c6ff88250f2e166c1278b770d16065c17f91590296056c12989910abe264a0cbc44d159e04cc01d83d908ce18847348650829f113456781330076170431093ff058e19449d68e69027a14b419f941480e30eec16e80708147052c2c14071888a16d4028c039028248943a98372809f08c4038833704620eec2b98207087a093ca0a87990f2e1e6c0a581410292051c83690f11fda1f843f1859b014621642dd85bd0d2a1a3c366805110ca219c3dc88190fea0b0c29585fd0bfe105c027842d08560a6c0ae82e68223053c056c5b703aa065c19a940d066204446628e051c2601346fa80ad2949044619885b703aa065c19a804103c2085411c91eb0a26076c324811107ca29120f0c3310b6e07540cb8335281a0f140e490470e6e1cbc84887cf24a207821e2ccbd198e2b8465c433183aa02a40cbc0b30db608e41a083cd0b6e065c1c68ae109fd0c560f688fe83ab16dc0ea831501660cd47ab940d16a2340c6878239087a349a18ac1d50b6e02cc19a8231281a4a2418a8b4b19f608e4688882d0f2e37fc6774237896649da0eac5b7032e0754054940d0aae00542618239087a1b3a0eac5b7032e02a49448231281a005425782390d3e20b43cb8dff0a8d053e04d85b7029e07540468cc5079a00cc19a8e13224e25cc39841d58b6e053c059833503aa09b465c93b90c8907560a785b7075e32dc19a8d831bb6411c8d39250829f053c05483cc829f053c05481c3008607549648015066e07fc08d8265007213dc12842238766153a0eac1f9071a0ecc2a784fe829f02a41d7414387c60f9c49d409b8b6e026c0a780b3066a050c04686c100864b24687894d0e92403c3ae4143828609b494486c119dd053e04d85b701660cd40a7808d03aa343c2ac8f9683ab0234360808d129a2e0c3a4414f8286053c94486c11a21050e0218143281607a4944848919c1050e944865f19c1026e054804306624b2400a82370b6e026c1188337044600e408d8265018a1734097823b131503160a080bb0189026e02180870b6e026c567812f089a4664202814300b20de45ff866f2b363bf40ea414384da4a242a3409b8086021c2db866900b20de45ff945b0c4e3bf4372809b078a050a334c043259200541dd8231038607fc9448f51028215d2198c23703f202a419886cf098614e654c853886634a24170c14f0d3d08de04682370152010c964808707b22aa4053801502260b8408d8495029612a48fa4237811a07e405480a7a512132201ec03d0cd20cc4978803d1a7a0cc451586690b6e369411b8da30296029c29e8d8a814f029c9ea4237807a369469e8237145616dc9448d8b0d420c5465746a18cd20df463c823b1b562a9c265941e846f0cc401e866925e200f419886690b6e08dc29e86690b6e184e0228abf06ea4e6c20c8e0322550cc601e8d3d1abe184c1988da323ea2dd43a443318cd234f41188d5f0b6e1a846d285ed0d8232bc1c38c791b560cfc553833115c91bf690280aa8d43357c1368d708c27357c3348da717ea156465786131b4647d43d787488c27357c6d3814f1b4a2fd4118866914de36ac5bb87971bfe35c20c8c3bf06de3bc400b939a807b02c40c8803d0155171e265920a8a7b0efc1ba912b008a2afc9cd850707da1074278c28f0a7a4d3a221c7b11b190d266b6905f1ae506ce19b8a66807b4bc401e40d789aa548a01ec03d01ae56845ae85b7036622c49e0837d0c2608ec44f822b1a6906ce6a08d390886350a06bc03d0b6e035c45893c1069208ec0d98369011241f4118887f0723052c1c841b386fa0efc3c993c10b6e13c40d940d781ae16dc35087230b8e363c6c6823123ea12cc3a78807023e13546ca833f0caa1b1c37e47238bde171c6c78d8d1b2a47d4259833f0caa1b1c3a788070df91a8606b85b70782133c11d86a107d201e4118891c8d4317bc3918d9504621a82391c231251236e4350c4cb07ca2a8206bc03d0b6e035c1df88b127820df43c984f10c270d240d9836889e316dc11d8231113d06ce22386130956551413e82890366521c8a340d789e20e0c78285c71b1a08c40a58aa713ba035c49d45c7a512171c6d644f18e4616dc2f984d5005a0e0c89588ab080a1a843d284f08d43141c8a98b6b1b1a44f48b6814b23ea1a843a6848121ca041c88a47a587064a246c68231029612cc4ec8aa101ae24da391c02d0b6e14362f984c189aa0f0422390ad070644ac455840522da1b443d28498832306440554497811a4a246ad43df870242a21c8c1411a9d03ce08680f2832302c40c8838707be34cc24b85ed1e0a34fc1db84c1278214641c88d34898317b47828d3f096616dc69c84110982351c19f86c715ca52cc59044c18bda3c1426a86ab0fce2c0c1cc944508f9125e0c885b70f460f7c6a18d3316ba2d6c0c885b71a720ecc455809d080a13cc8a784c11a7e511425984110ed234c42868d470d8e083469b8131058e204c9d684970ef241c44a7450d8be2135459244c1899e29bc6a384cb1a66350c10185b71a6a08ec10e822b14a90f7e0c8920503220f7c2db87a287bf06441c380611156027428684f30a020f7c3f387b7070e1f9c11887231b2213046de47238462080c2db87228f6f)) (q (ReplayFast.packedGroup 6 0x29bc9fb8d2c814f12fc08e82311eae0eec2b982dd19de014c4a693c70e921d3c3a6864321be1d54a27883921ca11ac0678203298a05940b68527028e05da04dc231077616dc1df853306d641e41b68ec30a3215442b88047201a1d243a7874d21be20e4872846b298a170c0b693f70d161b1419987191a59020619a82da8027003404585b7002608c40599205023e01ec04d80810add01ee10a91eb0a2601ec03c823b003a23fc47982fd048e245a040c4bf034a08c40409289129a02342e68749089e1d5427b4081899215d42e7844f0029004e040800d0166004c0ad80a7022215ba053c3bb097e0ffc05380f700a64a2456986cf0b9a10f40c0d5a9002903de1dd869f0ae61cac20b80152b5215d2053c0a725121b3c29c808c814f029c2614013810202cc118800d0b6e10941c292a70026310c279863b0a020d341fc82a70812187c1f88181129a1d2480780f70cba10bc101877681ef25343a690e50e9e20e43a4875520da437c0298231077612fc08e8ad3296a11ac0b2816d019e005409e814701ee16c409686ac81ef531493180f70a4e080c0bb418187761a7c16e854682b716e40ea834c8103003404585b7010208c40599205023e056c8f581d500f213642b7823b097e246a0adc00d013615bc25f811d07fe0604029928910d215a208fc6c92392056a040c5b7046202042fa80b50dc6132c26f811e810302cc2db8231001a021c2128385254e004c621863b0a02136420483ed01020f2c3d54181897613240c084dc81030e142a994ef26ba154411f80b509962ac2006c0b1001a1bf4040803d08b602acad086c9092e09ec94482268103003405886fd0156568404080b1001a02ac37e81872b42046411a808d1eee3c420c3c00d01621bf42db82f90155060608e80391e990206944894d0f1a0232006c0b10156027445584f30c76020401e845b08120fb4458800d03960eec16e8d6d251235d2006c0b1015622ac04e863b010200f422d840907da22c400683f909e64bc453781811b2236f44a6811d24564fda0c0c03d030225343a4906d24c64c041018d688303356c0c08d948103003405880ab013a13cc1c182310b6e0a84040818705f2092c17092891f86324428642e187063e2462c850c84970e0c13a87c5095608ec47c821d111d061e05880ab001a027427982a10b6e4bc40c3824b129a1d2439e803502323b3c049424b9da204647bb8f12830f22ac04e863b11621e8c20c84088103027427982a1115618ec22d840907da22c423086e8801b02c4055809d09e616dc231800d007a0a84040894d0e921d3439e90e5030e4a241258fcc830f014c9788a0728063baa040cf91029647d408c84a8801b02ac05885b708c602742798231030e003422191f50e9a439408e8f44801b02c4055809d09e616dc2318187097e0e0c01f83bb0a864bc41708573001a253404087491ac241b47a9400d9b1a356c08e8435001a080c1ad42e1897e3d5c3788d9108220b820c3c4230542061c7c88eeb25124bc47e6450d8a1a3c122bdc03f11621e8c160456f89764a2432c423fa90e08fc2b5c28b20cd15667ab85588acf4a2468545599a164a2468d4423824212fc0a591f517e60b843a690e508450b861dd814b0bc247d211ad289046a3fec75440a785c2029a051c1410145155e1e0900882b7116c0ad43198232422c0a583190e81153e25f8444806f00dc05e453da3ce41e2295c035243d0b061ba939b05820d6227bc1a9002909c631e82710c7e4e2a244d16d22551116073842d885624ec1f1895088570f94a6c441f91b20f8c46f41179862045a040c34b01021f9220bc10f028254c4a3642b18a3e26aa117d2f1045e14f206cc0d921360ac20c0c11d0ae61a4c94988030ffe420c88194f10b26060406743c588ae19421c5c3c10ce50dce25f93d083230dd40c840cdaada033216ac39f05a90cc61d9948c85ff02a407d42e58e0a03ea163c58501f50b0e14085668537404407d42918c5a03ea140c5e301f509be0448119010e04246a7814b1a61066e320819a84a7101c20f41cb9b6a36440e58d7684934c4c35c422fa5e2184a0c3c1871f21086e1f488af16264c4c45d86b90c6e0d520e3d1d707fe129c3c241878f1a2532092c4950b1e071c2644037841626043a1873f0f02440c117856b030e00dc09241d3878603ea0cbc8e107ca2362038c12f002a065c0e9811b04ca0cdc038899483c30cdc0ff824883a704bc00a81970aa9056e01e811102b601420cbc2710c7218fca234051808602cc068838101ce0144a05821b01ba193c3268281052219240e989b70add03760978acf0702310c202804304e6140459d914f27fe0b1c00893ad099e1de413780dc80a3039c1c08c43080a0fe402182730a02034459d85b7047607840cb82530266014401c829b1cc2562466c429b8462156448e8b4316820f9c407425384360e4c118820314a5065e59d80d101ce0e04621804304e614040f085b7047610141fc8197046204cc1298bc5178e44f48a793ff123a0f9c49142538212234a0f0c5b704760b44138821b1a1211ec118891f11fe0b9448a41979c8e252466f415b802604420a7c12f0236234c3968071a8963f82009c0a90025013ea0b867c80270e146218405254e14042799205167616dc11d804f0d961d1461a86850f064564310857b0026) (q (ReplayFast.packedGroup 6 0x2243568105074a041c09d82b905ee0c9c2b8808f014709541a4408f83e208a4739903b138e1e440a58743219e363203ac07501ce028c1e1808f01e6021c16b80870192055417592531d362f6c0e742eb9a4633642599282811f028c1e1807501ce03cc043808f05af111c26790ad0086032411a904f20ba3e7c9c583810c6a021c98485870a1e133c22383790f160f2c35d4235805a0a141ba8f0483ab026447f408f810e0f0c02180c9011e0ddc2f38381050a08d41f4408f82aa023c0ea8197026606241e38141148e335405e81c9066e081c887938683ab0424667803124523972047c15503e208a4047813303120f1c0a08a4707363352047c155011e08a40f8815503aa0a7c1cd8e9883ab021c66a8b41039f08d41dd40c9810e0f0c2268acf074a08d42c392f904a6193c32480c926ba17a42f39048831304cc04c83c709ea239a0b3c4b30859049646985c911c103ce03a80aa814702cc03ac0f3015203cc1e18075088e133c856809d11560e0c2028f05005a413c09282470dae45b40c4407581e6028c455838329ba0b5ca22807502aa059c0e792ed043a23a40ea8daf03323cc20e7d45d20be073c2958e9a82cf36447c88e7d023208da03ac383115602741e18089089a01d41d287c502fa059c82f8daf03321d1a16bc8ab07f202744588021083240cc2ec81550f1221ba079c0a30e8a30d40588087019a1a7c1da82d7088e413c984905d271615c42c383850d0a0af41bc85b1002a07b407942d7a0be1a0215bc40501f21882123c4cf088e44249fe41dd949639720eac14b0822273203ac1d51156022403a824682cf10141fc850702ce183430c825281ab36b45258f2e8147028c05480a301aa0e1c97688e9043a224c4828389048d035605183c301aa111c26790ad024a027445583830c761014782802d209e48dc4398c3d20d2126a092c4cf27820df421181a7261246342e5887320d24ff206ac0a30786049404e88ab070618ec1fc840529ba196c0ee815501aa417c0e780350232433c1048675243e1cfc52384831d3d073e6d983912236277a06ac0a30786049404e838311560fe420281dd02aa537431d865b288a00fc15b87c5124e187427482d70c1e03540e7888281ab0e0ca6e88ab013a18ec32d803f07860e949cb935d00da0354962802a85af07c410e8a3711264e5c50f42b782aa10141fc850702ce183430c825310e60bac441948700ee291c29f888c83bb13cc044844d074a15c42c487c502ce417c0ee811904ab082403f41dd96de2dc48b6416782ce00d408c8f4d18a2314c8b6416796d22dac8b6412587864f04458837d0c9a14d440a88ab04a640cc43940a381462c640588125088e0f240b38257070a0b5c82e8aa903ba2a64392416796322b3c1c282d720ba17042578a9907b1049658c8543254e0e1459d82d70a02310c1fc840502ce13dc2c1812509ba00e44ce416780762b3c12a905f0dc2059c24a4255959e00ec257877b02cf188403880f98d4e0f12051c0b1010e028c06682bd01f216d42a3814102120adc16e84cb0a5903e604393090ae207c411480f9056e46e454c903b0e9e42445bb846702ce118207cc4c30aea095407c84c8857b021c98485870a1e2b3c1b982bd209e17e4064425583e22d4a051c03b09be095405184f709ba160c1da80532b4e02ec08487490e961d3416e87550fa6439496e816300720cdc230849489ef12cc82f92830ae90956097940b03d213dc26e854100a60ed454c8255092a0cdc9f2801489ef417c26185470772052c11485a31ea20cdc0e184c9802a503426444df810e033226cc453253d12ae1f188ec89530cdc89c4497a96a005215ec4d1057a4be2241c7e30b8d1186a06801488870cfc349946e887b133c0ea4423a78217140d344198786022422683a506fa4f0420b94dd0b8a04c40d385fb043e2c541a2847914d1105e1be88b11dea2f748fc8762879717a44c6906b0cc2524a1e3c14b0776135458a834511d50eee259814b11dd08d61e183e307ce08d4621437982665034930848286e74e2c09792f9288e134493093e51ff90d6e82f8d92819b033458c8e6e85fb010c5a789f727350b869b987d506e50b7691692ae85b70ffc08e951d22fe4a4a150d38b18860e04408427b806a04647a6424791560f0c2f381d5046b03249cb4231963204aa113c52f19a9079e90a81e683eb3a549298d1e82173a5468f810b005e54220f3c00d28a2336a0eac3872215072e0c385568353410c0484037806e3bb20c3c6072509056e3658119006a12fc98b933f0e861cfc3a08685072a10cc3c8910321ca07d40b8892502ca48740f3411f86f201641e3836d28b60fb495140f7897e06942ba40518152039a009c3870fcd0036006801300a202a400680430c663d5c2db854f0222346c053856681db12fc216400187fe04747f480011e99029e0218633169e0b6c9cd851101d90146009800d0152014204dd4b50eb606a2028c013001a16dc02880a70222026c2ac40a7897e039c21680128137010c5a782db045e4e6c30e90b080a3039c009800d00863d5c978838104e60144621863b08120fb404d8d1d19c6029c4e28d0a814f0efc1b585511275026e00680130702310c02182730c764bc4028840907de0fb41fc84f3010e3d5c25f811d0136029c6888053129a21a43a68d2321ca) (ReplayFast.packedGroup 6 0x34023875f016a00540a18605029f048c25f83ff0951050e05a8015001a011c3af81430b3e051e006810d02820cdc0b1876f0ece13f20a1c0b1025e0034023875f016a005410383370236235c11f8125829e08a427e40b5808e003405280b50bee180c19f823b07a213f2052c00d008e1814052811f86ca167a052c00d008e1d7c302811f09fa0294314822903e208ec096811d130a02cc108834d07ea2a64276411f801a011c3af84bf0e4e0fec27e40b58d5e02d408f81331cd1047e023800d01f2167c3af872704124c8c3a1873b0f22284c94d84fc816b047c371800d008e1bd437580b50bea02c405981331025047e023800d01f2167c3af84d10c5202c4059940d039a0fd40f484fd045205c494d8fe7240103e635786e3026239a402380b50bea003402386290dea1bac247840506321c9c02180b3281a0e1495380f9229d04169fc877081ff0f0c1a28ab3131a17a436984d32b7a127424f83f3036245d207bc5c520f103ce2fd83bc81c30d144c687cc81ab524c3548978815f050419140a58452052c1dc8435014a45f43a440a387c60f944f0409f899610b2047d48700da05ec9744021870653744558405013a18ec01f83c300421e4c45880591096205420e903300fa047c5168195032621c418885fb162a2242023c09f0146011c03ac4bf01521112023c09f0146011c04780750152039c68e803124a63a4c2298f29045202bc06a8f890a52449a06ac043190a0dd45a7834f05820bf4459935d07ce56a43d040af8792134c36995bd093e0dd409e951b1f11028e04f8047011e01d405180ab023a027445583830c7656f420483ed116202bc9fb8f3d1f3a471c6de40af8ede1db439e8fed262e11746c840a38156321404e88ab0c0e03bc12f88b101c1027e023808f00ea197425f81a50b62022404f871b231a15c434280a30d3e033405940a384523fcc40d874d0d964394ad48496813f0ffc08e84bf267e2cc498b815b08721d040be90e5202e4fdc0b6885f08d5011e04780750146035405480e701da011c1e4809f085a12942658d211f1a00c4929912709b23a5a04fc047010e143c00686e30bd229bc26986d32b7a027c2168961015e3424470811b02ba058449791a30bb624a41778efe815f1b4c4b086e30132243410381f10bb624a4057835112b216444af82fb13dd02be9c58947085225746798565039223f204fcd1b1f0e4e1c8d3923c808f010c04383c906ea2d3c9cd95bd0c760fe4204861f07de0fb4246834f06d6432c17e88b30ba2011c9ae84a3094a04f4079876f0eda027c86f8fed023a02ba079c16502d6041c9f28b14813f1db43b88fed20de027c114938719e50356051808f00ea02ac04e88ab070613cc31d83f9054e181cade84090c3e0fc41f688b101aa12fc08e80f30886047425f8d7b04124cfc1ca807e81e712fc0d2811d25f60fec6ca8d5505ba0c7481d40d581aa041c08c8d4d1d8e35c454b8d8a81ab03546b88f2d219e410488340d583e208a406a91070f3a2dda06acf8d149636aa064c429035e257205fc5e90ca5028e059808f00ea00340588087019a028c25f811d07fe06942548015017e03dc16e813d019216d408e82dd028e06943b284a9002a07c497d8a99237215dc2c787490e9a1b4c10890df0eaa4394489846b019e05b40f28176819316d402983b507924bec3fc857708661b4c2518079187a310a05fc0870a1e03341e48453231a209c09695a90b0e02fc46f84e10da6032416e813d17d103262a38229024902fe01f948700f201b40bd902d18860ad497482a7017d028e25d83b500a6028c2be814101764b543a4874b0eaa403c3e9810905ba49c406380050466152a051d18d0ae2152c40d8229237210bc3a795a9212220b400a408f80ea023c06a80f301ce02ac0518c8b1a463ef492984bf023a0ffc74d80c9072619b49f340a381aa00040518d1d24f23e22079c075011e0354054809d115618ec20483ed1162038408e80011b5e3e448e38f3081c33ca46d381991f11035632e80010d01023e03a808f01ce02ac043804301660354070828501e612fc08e83ff034a12a405e80c91cf233541da8031224e1cbc7f689631cb9032602180872b5204b446d88df054e181c1f1902d0c76032420440f39f0a34641da93870e5e3fb44b18f2481c30f0c021808706ea2d3c9cd863b08120fbc1f683a506d617140a183e881ab023c0738167016503261f891e71d8e03fc1948159051e05ec07040a38002010c1ba8b4f273618ec30383070812145c1f690cb008e48c4911810702361d2c9f2906f270e33fa047c075011e021c05480cd0146000482f84ba8147195c26e84bf023a0ffc25480a3034a160a051c0152b52150454c8494811f01d4058809d115618ec20483ef07e20fb4458808f0146353409b8155119a05040a5839103ba39e2051c8b1013a13cc1c183c301120e9402b8571019203541a481190145035611489188193232c1938104811f01d405888ab013a18ec20483ed11620fc41fc84f3290e023c6a6813701920d24051803504120e547a685dd1e49032601f8383115602741e181f101920354978806d08b2087443c802a81ab507481880d500ee26ba06ac0d51f1d0326259814b0772000416e89711b15023e32594871156027431d840907da22c41f783f10c3e181c15384f30786))))) (q (q (q (ReplayFast.packedGroup 6 0x24e89284cf07822acc381871109323c141ba905a80f3021c1c5800d1a0e00346848a6f03d23dbc2d48f06802301cc0098051014a039c03b8337023604bc46b83451566425c26a87630022237c46e943b084e238a03bc00d00e6011c0288d07053e02f2039c1030027004c055406d8966052ca33922b02d5004e009807700da004c02880a5008e003409a912507f201cc08c8079066e024c0578ea3028223344c688d6815f011c0528051002601b40398d01023204d43da868b01221d0c84191430139024e09a86f901e501e67388393219e00d439f9103244901ce0068d85066e051a01bc00d07263a8c0578fd0802701440528047001a00dc036801300e6340403c8fc9072612fc8b59041296901e64fe813b090e02443a090e500f20cdca5a84cb097e3f2c46888d702c602741c18a6f154604f4574860a80f33d8425f8493022e237a039cdbb1b52053c6c2401380a2003402380a5006e01b40098d010112155c2678453078204640398c9b072600d419b80930e8243940b1813d27fa126c33f809d1156139c12f4073801a014402380a5006e01b400981191a0202242ab857102b9004e044855716f20f0403984cb1b7e004c0ac838309821f12039cdbb1b0a081c26781b880db02940288047001a01b425980bd1b62323c08d815902863e4a036c051022a01440528047001a2de46c28db10236285c0ac8d92806f014437c8047047e0224052807300f201b484c80370aae15c410f80b51a0204640ae81b307250576048874321062d7a05ac00d1b76361419b82070e02294201bc079014a014437c8047001a192c05a815d094a12cc05e8337006e056445592f12a2a507433e415d80a204566808119035202440a58741017a4394a5a40b5801a36146d88337029602d202ac00d02b9014e1fc88aa80a301540298077014a011c0068051015203b40fa4051814a0154029805100ed040e05480a480ef011c0068115026e0294055807701ba0e0c46c40dd878202ac834809d11560e0c31d80ef04ea10241f684a30936134c2b586dc80ef011c0068115026e02ac052815501f20404466896905ba01e40368077047e0f741f3810306da569406e405380aa0294023808900a605c4ad48557030e0a820b8c04700aa014c05280ab0112072c455405380aa02940238053025a56a405480e7047600340ae811d00020c24469415d9a3e3caca2c8ee680a7003402380550972029405584630206014c9188db10287471c7994103801a3e4c0008f8a820312cc25f8fbe81bb2004358814b023236c202ac0a500aa04cc0548087008e037408083c1088e133c3da912504ae1abc353823d07da040c0218335169e08d48a7410181ba029402a81330152039c006804702aa03e446681430202132c25588ee8287003435784d5090a0eec1fc8e9d12923492080c1091d49037605280550152039c0068047281a035c0ae833f09960374267892d145a040206ec0a501ae015409980dd145a2cdc9fa86c305de006c53640dd801a011c02a940d014a02a406b815d067e039c02181430c92037441a415d9df234bca2c8f3e828708ec06b940d001a24c448b82291e7e308c32a80dd0425040e22384cf078208f412391f320b502d66d884b313aa0f9c4eb4055816a0294023800d00aa36ec64d8ea3006a057202ac00d008e02d405b80550666050c05240b580aa0294023800d089a04c406b8a2d0c623f8405a810181ae04c4226955701120f0426785570f6a4494856823d0d6a0bcc1f6905b0f5a040c1ba84e70d3102d65168131089a116c16894b3166e040436182c505de0bcc1768347055a00a4474890f11ce2444489862302924b3a02ac0a5008e003402a8dbb193600d405a8ea302bb487c7cd80ab02b315ec17c40b59b76046406b80b5067e3f5a02ac05502b20cfc0528047001a02dc0ae80ab02e2082484580350e861cfc3c8910302ee05044229225072a0fe49204177806a08240068ea50d5e493c1fc80c7001e4a6c7314171814a0f04023800d16f236fc00982f90e021304125415d801a011c05b80a501f202ac0ad8209063219d42318f9282b7003405b8d53046e36c20acc055014a011c00680b70287050c1e08447099e095c05581470412422c3a18741212243948838163027a05049fe849b17be3a9436886af0026493c75083ed049e094404e8229038645b47224147801a02dc6a9814102c61dbc3b687611fda41843854143816e03e40b1876f0eda1cf48678d5310d636c207cc14102963a7205bc1190212354a02ac0a5008e00340449557089a04c407c833f01ae36fc6518319211600d47e9873f0782133c89285570f6a440c11e83f90c6e19e41f686210232022405580c7007e027402a80b723d103e60989557014a011c00680b502322dec05580f9099e1ed43578dbf09962bb4409878681f30294023800d1b6212cc0a5816b0eda3fb49578d93077e105a05ac13111ae02ac03c899e814b011c006875f016a1814052814f002902d6058800d008e1d7c07c8015040e02d419981470b3e0496006823b024903e605a8333008e050c07c800d0b3e0504a0683f50ebe04240b1876f201e1bbc27e40f9801a011c3af8143281a0fd410180f90c0613f42bc822905b2464a0a1c00d008e1c9c0068047016a0ccc84581190e82439488381630c06050407c859e816b) (ReplayFast.packedGroup 6 0x29601b80490266001c015809300ee00340738155078e349474e88470179024e024802b000e003404980a90149024e0248011006e041c0158007026602a400686eb0b3e00540a080bb066e058c3b787552a5e08e41fa4049809202aa03bc00d0b3e494c30840498022001c01b8137026a1adc015803f240a02c404e83832b4222ac17c83f9080a11cc02483c118f23c1412b8247005a169c93f81d920ee1b6400f805583a20c3437d8fff21490126006815b04f63a742958f92806f00ac0038011001a00dc0218adf012601dc02480e70166015425f841e8093010c56f80488127046c89a4077802200dc02180870056001c006807701ce02cc0498235011f0f0422384cf04ae05a41d24077806e00440218adf241e00ac003800d0152167c1fa801500720cdc13280c4806f00ac03b8007011e00dc057836503cd02be006810a80ef001c015800d016e023c057838300ee02dc06e88d8815f0034052c11f0c09023e04780aa8127055407c88cc811f02c4008802b000e003404e8383010202dc03b40818f6a169478240778056001c006815501f2259a01bc00d1aa60d946d4402b800e00442c080fb05020f0c01b8087074a010c0688073005601b409c8093042e22049c5939b00ee4c3a039c04305fe160407d83c3010e0e941409353088e024c9c5939b1eb21c4a015c04305fe039c07d80d105ca16041e18087074a0a0404082d500ce499c1b4802b0126136c4a1402b81f6034403380430b020f0c04383a50502112c03985ad00560dd49cd846d0521020668482ff01ce160407d83c3010e0e9414080810126023c2d5938a811f03ec021939b15be03441e182810b0216b4288808f0cc209f40af409387de0142047c04318864e6c1f1872112862acc210408181f606fc35584d529ba0d44242406d8b0203ec1e18087074a0a0423a8099261d00de008800700da04dc6a686fd010202ac07d8581006e0e0c43d848c8103001c0aa806d1a9a04dc008808101f60f0c14085810d9200dc01f809d0706568445586170e1a180414883ef0e12068c1d2930f04320b3c00f81d1061d020607388cd0282052c1c882271d1d01e607d83c3050216041ef80d3115101de3868601261901ce07d83c30b020e942378073089211c4190406d80da02aa039c0fb07860a042c083a508de0b5423894e5052101b6008858101f60f0c1408007070622ac1488f0508f211b40aa806c80bb22ac1c1805d116100ae015870c80db0e94023c87b04de220a015c6df05aa0a248184007802200ac0218aa5008e0034003806d01ce01cc053807700aa00349c3872f00de3fb47a591b91e0d015611d800d1ec2015479586ed042a0c5203bc23b1a3e341c67c811d03da08a40ea88d280e7003430280150c2200c48ae806f897e0ffc08e87310e6a437c3aa90e5179901b600380110056010c55280470093481436480a9001a032c30280150eae13b408e83ff097e0cdc17082dd02da51bc20a840f02921db43b886911fda1f3c3f18ff3193210c41168076800f00440158043154a011c044800d089a04bc003920f097a039c059806f006201b4024406f9a0e15546754001801a34940008d1e80db155c267817280930124006922900ca3bb48b38f32800f0044015844f008e04bc054920f002a001c19b812480af293c3ec402b815600440238089001a4814039806d00f2568404e83830aae31e445980810022011c364809d0b3a140c1c188ab2b42481401f8089001a00dc08c83f1011e015c0bd802b00de0a347cc91c71e6d02062b88b7b16f2359c6bc81131036364a03cd205001a032c37586f50e4e1d5c302859909da048425f9317267e0b8416e873b0e7e10e421b841502921f3c3f18c990546148c03bc51d033501ce008808900da01cc04e83830aae16747824073808e0034008806d0dd61bd42cc84ed00e604648e384fc80e702243938b7b16f222ac96d855680db011c006806d016222ac23183f904f63e4c08c814280db011c00687271b62118c1ad4047811200442c080fb05020f0c9a983a508aa113402382ff008601441ae939b050a1cca028d39509ae1022023c0ab0022160407d808907860e942268455002203ec01bc09d1156144420440138b0203ec1e1828126a619ec04e4011806e00440098051014a011c00681390152039c0398337023601b446b8345131a134c46688df028212fc74a4073801a3d841b28e70806f011c008803700e601b40068337014a046c03b8fc91a5612fc1ff93e728de1dc434b906f1fae44045378fd480ef00dc08d8047002201cc0368453014a0f04073800d066e004c0288207029e347c64480770132240c1a284d314de02047e28f8b253e440203bc0e7032d01b619b800d00da053c03b406d801a347c0368fbe80ef00047e84037802202940288047001a3d84039854e8023011c0288073002201dc19b800d00f2046c01b88471d4500de05280510026021c01b804700e6004403b833701ce024c1038079108e02bc09e93fd0132240c1a28707121902be00681630eda3fb42bf93608127111c3da838b0126235a03cc00d1a56336c0a0810d02c61dbc3b38cf880ef003468392531ce100de03b804700a2004401b800d01f205540398013014a039c0c4811b1199004603980a50026021c0288047089a04bc00887b50716039c03c83370942)) (q (ReplayFast.packedGroup 6 0x46fa41dd800237b20edc0011c2107560008df283a3000471841cf8002330a0e6c0011c4d072e0008e32838b000471b41bd8002384a0dcc0011c3106ce0008e3e836300046fd41af800232e20d5c0011c7506a60008cc4834b000471e41a3800234ca0d0c0011bcd06760008de4833300046f441978002376a0cac0011bbd064e0008e40831700046fb41818002332a0bdc0011bc104fe0008b3c823f00045df410d80022eb207ac001178503c60008ba681b700045ca40d980020d8a066c00116b502c60008bb0815b00045e040a180022ef2038c0011711012e10284b680770edc1cb400f8002003a00ac51521b5001601f8a7d0c5e2ccc03e40038162000400183ad000a0ebc00a85b300960d0427f803b079a00e437b403b8002000c1d68005002a16cc03886db1136028401d8b3b254e0e146218501056d02860008071014203341eb40718002000c1d68005002a16cc0008071075d012e00083af075201c200ac001000a000c1d680ad06820ea40258014816f49b434140ad800202b41ea84b3016e0e3420883b10ed102de00080ad0b1a00141d78203016e0f540a284b301e2055400183ad007601641bf8b1902f627744ec89cb13b6158c2a885f70e1e156c1b8836f0132036c8db953a816f000405683d5000a0ebc00183ad079a04441eb80fb068202dc0fc838c816f11040a28a87235a062c40440ad8002000c1d6803b010e1b6c44d8447015a005496480a107ae02dc2c380cd209e0de49c540cd8002000c1d686db11362482050c00100060eb4099800500764b241a080a109fe0ebc36d889b0f2a0444620901b10261e5c2688b77067102b60008005009713fc000810d075e07fc19b82bb0072099405d87c305cd0016212800100060eb4a06801502360cdc04383cd015a0f5c07d834109fe00142d980cd071a012c15e83d5096610440b687750eda1dc484887cf0fc6044caa18360800b00040788003075a02b41eb80fb0682503400a820702360cdc04382bb019a0e3407a83d526120384a5890c12945000e000845b097e003c07d834109fe047c0be80d90b660ffc34680010006001408784bf0de60ffca3688030ff61ffc09f880481b3000422d800f01f60d0408f84ff097e03640c0411f800213fc22d800f01f60d0425f80870db6226c1d7811d00720ffc0c485b302020ce437b83cd070a4a9c2f28c4302f6140476c850f07921b4c12f9475023e128a0c4c4bf00720ffc346417f800213fa0bdc4f3205905e605d955e82ef00041b34141a69e13c4072954724cd024633b800101523c1469f80910d1605dc7198119028105de00086b70d560e9c2658e368123000478281a71c2216dc0488e3302e6481428f86e6812300041f483990902041c78280a91a7e082404887432106498c2799088828308240a0417380024814718417180024814709416b8782133c3d19089115610140a4914e82c7057c0b58163000205cc7148df1075a05c42db80a91a7a09844198331045e383a0b9c0011be208ac2db823b075a0e1c0548d3d096a0cfc71785f1154d05c600083ad015200041d68ddf1a7a500c3a19083053105ae0af816b00020eb47158e292b42100a0b5c15f0a8605a6000803f075a38ac3198e2882c700040af83ad015213e469e415f800233020a3c147074905762c082810b5a0a441a8847c82b706840bc850503b614dc14a819c828f1ea40a38498829707040f041498c2e11440a38a8d0931051e22887c08287186c2c5848c828302447f2915682770f6c1f5405d899e0172092c0890a79031e2d383e8813702741c08ee280f7000471c400f875a0f5c00783ff097e047409d807b0682049400a95a909fe0ebc0f880c680f7010c1eb8aa5002a026c1d780b30f2a01ea09dc00f075a12fc1ff83d70b66020c21d80bb02760d04346946d1fea00c43fd83d506ce30bc1a6838c8277003c1eb80b3240a0f343ca84ff00f609b41d7409b897e026a092c43f21365272007c3ad06c61bcc1ce83d707fe049c01a84bf262e3ac499f868d16621cec39f8741086e10e488190e5202e24940b2816d08d6003c00480b90626054419e862b0ed61e9c13b87cb0f2a09740de85250355048625f868c818f08ac2b980391882031c3c7901b0f32440c412824d019e05fc2ca411f8eea4a2a063c755201e4a540634117838200cc837877d2275045608481451199044e103825082173b641d241038b024d4c33d402ba1d20e540154101898a110a07cc3450d7e269207bc0fb07860a042c085090e1a180456a40f3864a06da06ec0fb07860a042c085d3065e47ba069d45d11664e2a065d4b1059a0e92062c43b07fe11a407e40b7810e4c2205ac1ef08c902be2988190814f517445991f6814b0f9c052406989f607140fb8068814b12c48a040938caa2572047cb4f06ea310c31d82fd0812187c1a74077805a2d3c1ba8c430c76010c04383c308120b041f780f706d501260e188be806f0b04458402b8d26164a012c87711490046044844d0749003632a88c4800f007c012897a8003001c008802b006e041c024809301ce01dc0478139042e029c00083c1010e010c142800d01a207d425f836517c2336c7508e7f220219ac215872f1d4a401c8014001801a03e4000810124d20b747c9408f800e00ac024809300ee021c008804301a20cd40528285011d) (q (ReplayFast.packedGroup 6 0x58c019804304e60704279892b0519008e01085b70a8600dc01e81970152075c12681c90bae0f9c51980a903ae0efc011808700862afc07280f312ea02644f581f104a903ce0b08a211fbe23da01ec0a9007903660888162807b00842a1902d09e6070c101803d04da06ba01ec0610bae075c08b83e713d602643cd8a3312ea05841284021804200dc1ba838304ee065c10184fb02b900860458381007a02346c1820300660dd40de802107fa449a01ec383070206a2010c00d045600f401b81e102fe010c13984f301b2008441440d99ea60952010c17f20de411c01040cd801a0444114403d8456003401b81e125e205fa01bcae1006e458c3ec8739007a13cc066817f013a44c40d740cd839240b40bf8383035d00f628f8573006e27fc8b187d70e521f44836854d0482498a01bcae1009a05fc010c0a9035d000e0548002801b036401e8021043200dc125800d05124bc411e8ae1043d003606c803d006e0034117403781b200f4022800d019a049401b80d9024a22ac1c180f30252134c10885e90d0e0a22092c00d059e0364079812909a6084421a8021043208e4092828906960ec48eb87d12552087a092c0d901e604a401e804509a60844252800d059e008410c80cd04660dd40c883ff2256139428a821f010a15e409582b7024a0b0407385d1023a24d443a8941091649ea095d46d0ffa3d9a094c23701b200f4978823d0042086400682db059d03ce01080d901e64d0c1e18219001a0b3c11b8693098a086a079c2cb01b10086095800d0042092c140858101b200f428985ad058646fc1e192f103fa04a48d485df047a568411c81c9051e0a2416381a3042251140798411147e2b6c575818f05a62b2a0d1c3c309a61b4c52081b70e3904ae00684bf059d008601e80d9004208f40fe95a1055100862db80d90bda087c11d822b185208e41c38aa6801b116c17c80ab025608f401e80d9001a084401085e9046e12c432a81a3034f0f941f38b1083470aac815902911660f9491c402180420a240068211082204ac06c84b3034e068c0d68b0707c62c920d6c41b0842182413f8660834f003410880d9096604ac11e8655046e537426a84c68347003410880d909661a72006c0d9043e133c095823d001a08640f881a7046e088c32a81a3067e132c5778a7b068a06b418087b4834704ac11e82370caa036411184cb0345069e06c8021007a0334260400d804204acac182810b0200342cb81be801b04ac11e80d9046e088c0064021834e036401e8c29047207f401041a781b2133c11285e9034e02aa112c0d90786133cad6822501b208dc0958223047a195410f803d019a08cc140821903e201141ba912b2736141c8278405112e4ffc4564225825608f411b80d9044619541e1821f099e0334119924f0f6a0894140821903e20a740ab9417112d089606c84cf07d24e344ae4223a8ba50dc92741a381b2133c593412b81b24bc401e405788fe0c1423e403d844a092c0958289007a08f41118211082203640d181c300ae22ac1c1803f288a28c453e8b090caa08dc2f48b0680af00f411e81a30446084409582890472015c8eb422582560a2401e823d0446084420881a301b216dc28f91ff044a1f645278238807b0bdc11c9205043203641c0908909e604ac11188ab288a0fe41088249049600f421a828908220ec41a581a3040644cc18588b70be208da17bc22304220924125812b051210440d1804d081649aa124c2f7059e092410f42f781b23bcc25283c302560a24111821108220ec4066823324f21da411c82b7115602241794249810a036409582890446084437e82190af213bc92282390ff60e3c455422381b2068c1e08223070229bc37e82370432080c17b824b0156179c21e88ab21120b3c31d8693043a22541248a8285ef068c06c82230dfa08641018a6f046e00f417b94f0844704ac14481a3047a0bec1258223043d0bee0d1823d03860364614823907064224ade88b3046e0cfc32a8a3b163e1bec573406b80d6449a17cc03d04950bde412901b1882087a095c12b015505769318117105104ae06680d905ee04ac364805d915622c4095837d2112140c12f83ed10961a8c0ac805d02b90bde06c837d077e4efc06685310af507ce0f9942685e7094c2c3801085df18ec22f4177800605da059c0030165082e105830282971e5c0a5418384ca046c01c81ff0382002406781830eb2002c96640098efe1e043ac87372a5e002488b4001800217aa176c0012a190bae000943485cf00045c542e580022eaa170c0011ba90b760008cc685b3000466442d7800238aa16ac0011b950546000815085a3000470a42cf800234f2166c0011c2d0b160008e08857b00046e242b98002370a15bc0011a610ad60008dd2855b000465a42a38002371a150c0011b810a7e0008dce853300046e6429580022ed2147c0011a6d0a360008df08513000469c427b80022e5a13bc001197909be0008e0e84c300045cd425d800232ea12bc001167d09560008dd6849f00046ec424d800232da125c0011a8908f60008d408473000465242378002351a119c00116b908b60008dd0845300047144227800238ba10fc0011a6908660008d428423000469f4207800238d2102c0011c8507e60008df883ef000471641f580020f5a0f3c0011bf907960008e0483c3) (ReplayFast.packedGroup 6 0xce00480390166010c68481e900924bc4139819d09e600cc0e09453031501be04b80490132025c01c8009072602cc02483ff03060674037910125e201ea04cc10700720024096822d0072002405983ff01fa31943ac9103007a1cd43b893f72202064c537807a812f01248cd800d013207dc01883ff012e027c162812d02420ad204fc009029e06ca04bc099233600340048049013e466c0068009036602640fb81f527ca06841018049038202fc1ff8071023e028425f8189023a039c15a80a311be236c04b827307ba061c085409f83ee06cc0fa82c50d360cdc0918625013e03e41038a6f035502fe8cd800d009206ac00481b327ca068401986f703f1028e46882b312d90266024919b001a00240d981f5013250341628337013e4bc40d5409f8392440488681128133039c8cd800d001206cc0d0820301320b1413887b2813301240d081c101ce07d404c82b501ae027c1024099a3360034099804301ce07d40048071021201cc467820703ae29bc26780c304e60074780409588222422046c4cb0caa069c34e40858112155a024c0ab00120b740bb80990092057c25f8085055a043c07383ff00e604040e780bf03010216024815f023a0024024815f012a06bc16e81772b5215e4042812d097e0264073808f07fe237c436827702020f8c0c095bd011a073a04ac04902be002416e814f04b901260bb8099027e095c04380d907c60f9402480dd01464c2427187cd0da6037c2c380cb01c6054c196871f012a17540ef855d01a1028e0e784b302ee095c09f809901b20f8c06e80a281bf021c98484e301fe161c09980ca81bb0f0c04382f325f1028e0e7817702aa1854051404982ee03641f283e303020cfc265804915d903660bb809929ba060419f84cb01b2442c57181a90cc6282206cd119009328b47ef842c801f01b422d800f0012003406c95a1013a065c279804903b9036622d86c881a31b4c2f481e3106e17541d1858701be06d2061c3c1088e051c1bd81490286030a065c447078242b489283ed1061030e86c824705161b72031c8fb0ac223da01bc31f05e20b22005c1c10062080408c86bd0e861cfc3c0906f2206018c01b800b07f2061427991f6816f02a400640998132008c16c409980120b72046c3b124f501ce0a280b680db0024055405383de062a028c053266100f60048039039500762b181d6801300240e980870b020e9400e845500220a0402880430012074c0438581074a007422a845705024d4c06c803d01864e2c9cd8041850a49fa00ec01d00e6002200ec01d00120a0406c806d011a483c31e80410132046c07393828133055415e80bd021205144b5408d80da055400e80090502160406c829b0442034407380410aaa0af408a80bc80db0074004806d0271010612a82a102f60d0c127401d803a00241408217261e1acc14d81d3010e16041d29353231a209c8f384e501b90076004807300120a0410b930f0d4a160419d81d3010e0e9489f8009042e0a6c440803d0186021c021939b01ed002601e80c3011a068410a80410012007406c82d9023e18cc8df91eb0a2606ac0ad819f07ca0aac0e48a4501ca470a046c009007a036416c808d03820392046c03d01b20b640be801d058a09ac9eb93b103820cdc47a4009807a0024a1482c4801300f406c82d9241e06840e0801d04c600c4004401d807a036416c803101da0b1400e920f034207041328009801207cc0fc401d807a03b416280d905b2026400e808d034209940ff890105662792046c03d01b20b640618099003a025407682c5066e021c0fc81ed01f6045c10383c1024a502c15a80cb0119049601e80d901320b6400e81f7007a03b416280d905b201bc8234117807a036416c8099003a03b4162811b066e295c15a812f03ee12b43b940fb807a4bc4061401d837607040e4801d034103b601e80d905b2085c07681a1241e03940dd81c9003b007428581aa81db085c01e80d905b2070468480e5807a036416c812d02660ad412d81f681b300f405480c281a30a042c08217042a100431e85ac811b0aec531808d13cd030e07d81f4811b19c481f4071810e003201ec003016600f4068854f01b100f600180c3007a150c0eb81c90b6e08ec93e80710456039c4794071808602cc2db808705ce01c40ee83bf06ea2d3c55f939b0a06097c17783ed07a60a343a881d502f20ae201ec0c3007a000c05985b7047603440eb8d830426078404681eb13c5030e00180b30186022c068854f0199030e93e85430166000c08881fd00eb039c076826e807b000c01e80970166034410b80b30b6e021c03a81af05ce01c40f0803329a207741df8b4f157e0dd49cd85031fc605048db407584563104136901b0352052c0f2403d8b6e08ec10a82170166093c12a824d066e08ac06881d71b0627ec1a285ef140900e601180b2806f00e40e092b72225008e03a8021806e044497880230042000c073842d1276132c2f88198806f022c0118195006e4bc40664037804606542db8037045e09ba011c17d0046000c2db808b019a00f40728257027e010c1c082731676310c279850101ce101431081170302132c106825d0266030c11d81af07ce08ac48e411789aa17c453789510966073a072c31b0006039407380f3099606c2079c38129b1039600185f107024e7a01ec08b019a)))) (q (q (ReplayFast.packedGroup 6 0x5c0218353001a0094059924d03b606e40528028808302cc00b801109aa22cc01183e306ad00a604981b8804702cc00d8025002a13541e18405080e51141a8847708da0e942c4858705da008c9cb87c90219008e059801b0786009413c8283005a02b41a3809a802b0f0c07388ab29fe4e5c143827901d10046012801b016600442f495a30046005c1f2801508364d7401280170166008c00883e5002a106c01480b307ca009400d85e92b4600b41e18041038a03d40dc82f3053a10441708109134d010604680b2805302cc45580e6802b1014157804506ad00460118017004a006c05983c307d20e0c1a88353050a00441cf858708fa4e349308029002a0a4c3248a608053006c0088587004602cc1e183e906a20e7c23e9261004a4bdc9c68589070601241a98017005201047fe8057008e0ba456a828b292d011e04581b8808302cc00d83c307d20e0c024835306a20094357825912860a948d8816f031a0bd48669279053202ec04180310696013415f4029a4c2159441a82ab035a1abc1fb938900510046059801b07860fa41c1801706a60a141a8802326a600441d284490896297c020862f0a2e1984274827f04fa030402f4041804a005c1e780b300360f0c1f4838306a24e3a011c0170166006c1e180250b020a049a983a50892112c0118383009200bc02383530081011e00d85810012003414081bf0b5a019c23a8471023246fc0eb8666805f005c01281bd24f20742011c3c30b020e94a6e829101ee11b41aa40178036005c0048023241a212c055402381660dd400d8017078607f40048025003e0db440a805d0155005e00b802300e1005e00b80b306ea44ac28380452736009400d83c30f2600bc1298059005a03ac49d40238166005c022939b080a0dd48958507004a006c1e18793003e0db41b788151fb646dc12f80e3004600ee23c8046806f022401281c505c20bac0394023880a006c05983c3004a0fa42e5802308f64ffc4568d01023221e2011c3a3074202cc1e184810d1200dc438401781660dd4012801b0786005c6218022802f005c1b7802f0a6a006455e4017802e016c1ac91b7216214d41b5402f8f260db41b788150a6a094a011c0b3003608c4055401b8166006c1ba83bf012e009422d8023001a002401e811100424bc43f3803b0339008e012801b0166118c8cd401b8096012404b80250036150c0738111001a00bca6880b302ce076a00dc04b0092025c012845b0036018c066401b8096012404b80250036013401191e30019008e93c803c8037012c0738097004a116c059801b02320034004802105a1006e05992f1032e076c1c08049004609cc1aa902d00360fe40068c6504160a8c0f384910262035c81c928d0371008e05992f1032e13cc28482d1004615cc107800c8097025c059809d09e6012c0278171037a0b4497880230ae6065c275800c809f012c01281db096602cc4558383012e150c088800d0232013c23c807d283a24da03ec0b300960e0c04b88ab004a076c25985430222003408c9445013a14ec04f804f08f21034209827b04c2036c202935d290e192c03e8b0d13b2148428d8549029a28cc0cd90010cca122203ec1db09662c42027c9a90a86076c05984d528ba06e432a86c710fa26fc09d89ba8097009405988ab288a027402585430a76025c02585430222003428f80b31156101c1c1811924060ac449c847916662c342138b1c809702cc05b80970766009402784110966012a027c0b3013a13cc0e88173039604649788573041e05ea025c0b3070602744558097004a028423c894b0122012c03e855f0ac608fc51e8aad048209140278a76809704640e88769053e04c402581e4814304644d880b307ce26ca04bc0250166025c103846311560e0c1669445082212cc054800d0232027e5818479134d022e01292790389020693c80488077064c01d818a80a70824029407d81660e1c26a85f1012101561008714804b02cc01283832336027a012c0b3099e015477984470782027c04590ad1e0a02ac844829129ba00b445584f30446413c202807d004a064c0d882eb229501f6016829101161b5c2448ecf02e9015604f808b01660f0400e88ab07061014782802d02b208ec123805500fa028202ac3831e0a00b44558405007e02741e084cf088e42b428990770e6631e4063808124fe16940ec801f026a1b6402a40a1878222ac20283831e0a00b40ac8247088e00fc2f984c10daa1bfc38387c5043a1ed400883a5026a230c00f83aa80fb0f042678447215a0e0c782802d1156101401f809d21ce4bc44548563229e05ac10e86d9003e090c7ff807c813f02cc006809f01660034054844701660f0403883a50b0e143c267800d001242b40218ef3046a3e7c82e8253224a4e2c97c81330c6a03847fe878b07ca035204fc0a90039026e53588c715a9026616a826f24ba0732036c16303ed018e0de8f5f03a10076059801d0a8600cc04b919b001a0024010811105ad00760598033012e012400e822900da29bc97882d7044e0654011833f04060704006901f217100761e08033012e0124267809911524bc41c080e71e0a02ac04d802109e600740ce81c100c5026604b8111015501be8a581d4805713cc0154033806602aa01cceb1001900ce04b8049001200e40378d0903d200cc03d82e30315) (ReplayFast.packedGroup 5 0x179c07383ff128d002e00280b300320734009806d0022003493c826f045e065400580b28027001400c80b30026003400d826f06ea02a403b939e8037073405980a90101004e002801900260b5c0e680f10166006c02488ab013a0e0c077860709e6097c458826f051a007c11492f10e2e065200fc57908220824059859510522c1c3f185e9099a089a00dc0050032073400d927904dd006e002801900c202cc0e6837501ce12cca6c4013800a0064004858105021bf400682290036004c024811908c9004e00280190012003407880130d92026200dc009001a07a410089830329006600c801b0092007c00486fd0012003409383ff0502160405983c3004207a498789830b5e1a2cab380c502063dd414c4021824e54cc23281d0803f006c024803107fe02cc00f838106ea00840ed81d503960744026806902f6479400681c922621cc43aa81fb01fa02f4ad48298804301240e380b3000a01d200fc01b003e129c05980e729b1007e00d8049003e00c405983c303b607540e580af03a215e41728005016607c437b81c902f6011489582c109e60dac2ca85191039007e01880b3009a071c0ea81cb003e0744978817b29aa01940068737205a13cca3a401f838e07540e58579009a00c4034801f265605ea00fc1d5039607c40e48595062e44c200dc0b3000a22ac04e83830c7613cc20483ef002e006c0ea801f0152072c8a5800c803f0f0c2c08291074a415443d401b8036002401c401b816602a400680532a65006600c82070066005c00d81cb007a0034059809d09e601ba00dc01701660e0c8f5817b03aa00f47bb800c803302cc01980b70066129c21a80510165005e0598127016d005600280b30012023a008c009016607dc01082d6800b02cc012801b000a3bcc008801501660e04779807925e202bc00b88ab188602aa00bc0b307861014203944508da0e942c4858705da005c93c8049015223a410e8094802f0b940868620802302cc00d80051de60e04012801920fa00ec1ab4005803602cc01180490706537400b802511565114008801f013a0014038802700320464003847b08f24d7401b905102ad008e0118011249a01c2011c01100e2005c0de81dd023202d2008c0b30046004404e8017015602cc04e8049004a006c021938b050a00a41fc80b3078609840ed82f318ca0a8a014c0310f3e1cc43aa927900620fe405983c3021a0bcc91282988047005c00d8025004606f40e8841107620a5405880b3078612cc3b4829f05e64be4455800d00c60122011c01b052a02c405983c3272e22ac01780488023005c00d80b3002213544598015004622ac02480411166)) (q (ReplayFast.packedGroup 4 0x26030854f0165000608e8001009200c4000800b003a0a0405985e90006003c03d81a503c21a4c004400f80020124059800b003a0a042f4800f032604149fb400f80020124059800b003a17a400781b10dee066400893f9105100460f885790166165427983e52255003e249810127ee00341fc876f2716437c836802a80134fdc95694a68003004405982810bde005c0048003001600141c188ab013a1674042813707f247ac004800d262e1d0c3a090910f22405c00091eb00120034007835f0a76004c15882048027131419f946d00aa0a82008c0b300221b8c0018005002e02a40068013262e1d0480b90e50e7e440c45583f9097e2b0c998846b019e05b40be8646802702cc054800d1156027427983f9002e082403f83950bb90046059809d115600b4001800b000a03bc303825f115651741c1827507820f9c2f9935d0932126c826907e800f009c82a8006800702cc0058a6f0026000c00680110166005c9789205033a064cad886bc8027000c00680b30022005c0058a6f115602741fc84f3262e1d0c3a09017252651d40d8400380060046059800b003a3bcc005801d0156021c059850f0012039c02484d3002230b49788381002a40b427980b309a600c408e8013032606e42df81b0802724fc168806b220d0046059800b003a) (q (ReplayFast.packedGroup 3 0x1400080090452001c00580e7016600741ba95bd044e029c13440098166002c003801d1de6129407380f2800f000400280b3013a13cc14680070a8602a40b495250019001e0008005016622ac030806d00160e0cade8227045251740464003839223f44a3893b0ada181c1a8837512ba2564460854512b500060598009009222ac002800b0002027431d840907da187c1c183c107d2134c0018275054e02a40068017094a0fe498b8741202e11ac34590e50e7e440c998843b006a00fc2438007124a0e94598816d02ca02e4131862b06660a5c16f8b15027a0c4c25181510ed61e9c133817d0f8a1684389832b0619) (ReplayFast.packedGroup 2 0xa000400482290016001c024801d01660044006804301ce003c0098015044e17a406881c9000623f4064842c802b1b8c265865501a6254c1f0895c8027001400080090452001c00580e700220034059801d2b7a089c06982688023001400080070092003c926826e801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34459 : (runProg 6 (evenMask 217) (s34459,get4 s34459 0) p34459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h36 h38 h44 h56 h71 h72 h74 h80 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s34459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1107 24),Z5334,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6394,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u57 Z2929 57),(R Z7122 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4210,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1382 91),Z5500,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2379 u102 102),Z6658,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3143 121),Z7369,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z668,(R Z4953 u12 12),Z668,Z668⟩,⟨Z1540,Z5752,Z1540,Z1540⟩,⟨(R u98 Z2570 98),Z6834,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3293,(R Z7583 u85 85),Z3293,Z3293⟩⟩,⟨⟨Z901,Z5086,Z901,Z901⟩,⟨(R u98 Z1856 98),(R Z6113 u71 71),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u101 Z2729 101),Z6987,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3495,Z7774,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u88 88),(R Z5363 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2221 u108 108),(R Z6443 u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2945 121),(R Z7149 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4418,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1403 27),(R Z5544 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2433,Z6710,Z2433,Z2433⟩,⟨Z3187,Z7393,Z3187,Z3187⟩⟩,⟨⟨(R u16 Z686 16),(R Z4980 u12 12),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1584 91),(R (R Z5785 u36 36) u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2601,Z6873,Z2601,Z2601⟩,⟨Z3316,(R Z7610 u85 85),Z3316,Z3316⟩⟩,⟨⟨Z934,Z5141,Z934,Z934⟩,⟨(R u101 Z1902 101),(R Z6139 u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2786,Z7015,Z2786,Z2786⟩,⟨Z3551,Z7803,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1202 24),(R Z5399 u56 56),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u37 Z2291 37),Z6529,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7171 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z455 u74 74),Z4666,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1470,Z5601,Z1470,Z1470⟩,⟨Z2449,(R Z6742 u71 71),Z2449,Z2449⟩,⟨Z3209,Z7518,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z5020 u12 12) u36 36),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5966,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2645,(R Z6897 u71 71),Z2645,Z2645⟩,⟨Z3376,Z7697,Z3376,Z3376⟩⟩,⟨⟨(R u24 Z1001 24),Z5195,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1986 101),(R Z6166 u71 71),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2831 u56 56),(R Z7054 u71 71),(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3599,Z7836,Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5441,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2345,Z6594,Z2345,Z2345⟩,⟨(R Z3102 u108 108),(R Z7329 u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4917 u12 12) u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1515,(R Z5709 u36 36),Z1515,Z1515⟩,⟨(R (R Z2487 u80 80) u108 108),Z6797,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3262,Z7552,Z3262,Z3262⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z5053 u12 12) u56 56),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1786 u36 36),Z6046,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2685,Z6954,Z2685,Z2685⟩,⟨Z3443,Z7721,Z3443,Z3443⟩⟩,⟨⟨Z1063,(R Z5294 u56 56),Z1063,Z1063⟩,⟨Z2054,Z6288,Z2054,Z2054⟩,⟨Z2887,(R Z7090 u71 71),Z2887,Z2887⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3752,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1111 24),Z5338,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z6414 u85 85),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2933 121),(R Z7126 u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4270,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1387 91),(R Z5517 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,Z6666,Z2398,Z2398⟩,⟨Z3155,Z7374,Z3155,Z3155⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z4958 u12 12),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1545,(R Z5765 u36 36),Z1545,Z1545⟩,⟨(R u98 Z2579 98),Z6838,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3300,(R Z7587 u85 85),Z3300,Z3300⟩⟩,⟨⟨Z909,Z5095,Z909,Z909⟩,⟨(R Z1869 u108 108),(R (R Z6118 u71 71) u85 85),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2740 101),Z7001,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3515,Z7784,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1151 24),(R Z5369 u56 56),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 Z2235 44),Z6500,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2952 57),(R Z7159 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z392 72),Z4542,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u91 Z1423 91),(R Z5548 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2437,(R Z6718 u85 85),Z2437,Z2437⟩,⟨Z3196,(R Z7492 u85 85),Z3196,Z3196⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4998 u12 12) u56 56),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1591 91),(R Z5848 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2616,Z6879,Z2616,Z2616⟩,⟨Z3326,(R Z7620 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u27 Z954 27),(R Z5150 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1959 37),(R Z6147 u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2794,Z7025,Z2794,Z2794⟩,⟨Z3568,Z7807,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5412 u56 56),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u101 Z2307 101),Z6570,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7311,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R u10 Z482 10) u12 12),Z4722,(R (R u10 Z482 10) u12 12),(R (R u10 Z482 10) u12 12)⟩,⟨(R Z1494 u85 85),(R Z5609 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6746 u71 71),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3232,Z7531,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z732 16),(R Z5026 u12 12),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5986,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2656,Z6918,Z2656,Z2656⟩,⟨Z3384,Z7702,Z3384,Z3384⟩⟩,⟨⟨(R u24 Z1008 24),Z5211,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1998 101),(R Z6242 u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2836,(R Z7060 u71 71),Z2836,Z2836⟩,⟨Z3604,Z7840,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3886,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1344,Z5455,Z1344,Z1344⟩,⟨(R Z2354 u38 38),Z6608,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3110 57),Z7345,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z4923 u12 12),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1524,Z5725,Z1524,Z1524⟩,⟨(R u121 Z2523 121),Z6803,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3268,Z7557,Z3268,Z3268⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5066,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1811,Z6066,Z1811,Z1811⟩,⟨Z2691,Z6958,Z2691,Z2691⟩,⟨Z3449,Z7725,Z3449,Z3449⟩⟩,⟨⟨Z1095,Z5316,Z1095,Z1095⟩,⟨(R Z2058 u102 102),Z6366,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2893,(R Z7094 u71 71),Z2893,Z2893⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1138,Z5345,Z1138,Z1138⟩,⟨(R u44 Z2175 44),(R Z6425 u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2937 121),(R Z7140 u71 71),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4326,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1391 91),Z5529,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2409,Z6690,Z2409,Z2409⟩,⟨Z3168,Z7384,Z3168,Z3168⟩⟩,⟨⟨(R u10 Z676 10),(R Z4964 u12 12),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1552,(R Z5771 u36 36),Z1552,Z1552⟩,⟨(R u98 Z2584 98),Z6853,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3305,(R Z7601 u85 85),Z3305,Z3305⟩⟩,⟨⟨Z921,(R Z5111 u56 56),Z921,Z921⟩,⟨(R u37 Z1881 37),(R Z6127 u71 71),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2771,Z7006,Z2771,Z2771⟩,⟨Z3524,Z7788,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3818,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u24 Z1158 24),(R Z5374 u36 36),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),Z6514,(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,⟨(R u121 Z2975 121),(R Z7163 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R u72 (R Z403 u71 71) 72) u80 80) u88 88),(R Z4563 u36 36),(R (R (R u72 (R Z403 u71 71) 72) u80 80) u88 88),(R (R (R u72 (R Z403 u71 71) 72) u80 80) u88 88)⟩,⟨(R u91 Z1427 91),(R Z5568 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2441 44),Z6726,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3201,(R Z7497 u85 85),Z3201,Z3201⟩⟩,⟨⟨Z707,(R Z5009 u12 12),Z707,Z707⟩,⟨(R u91 Z1598 91),(R Z5863 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2626,(R Z6885 u71 71),Z2626,Z2626⟩,⟨Z3352,(R Z7624 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z970 91),Z5165,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1969 37),(R Z6154 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2803 u102 102),Z7029,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3575,Z7811,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5420,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u101 Z2316 101),Z6582,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3052,Z7316,Z3052,Z3052⟩⟩,⟨⟨(R u27 Z524 27),(R Z4906 u12 12),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1500,(R Z5647 u56 56),Z1500,Z1500⟩,⟨Z2464,Z6768,Z2464,Z2464⟩,⟨Z3240,Z7536,Z3240,Z3240⟩⟩,⟨⟨Z750,(R (R Z5038 u12 12) u56 56),Z750,Z750⟩,⟨(R u98 Z1752 98),Z6016,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2674,Z6928,Z2674,Z2674⟩,⟨Z3390,Z7707,Z3390,Z3390⟩⟩,⟨⟨Z1031,(R Z5225 u36 36),Z1031,Z1031⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6263,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2843,(R Z7065 u71 71),Z2843,Z2843⟩,⟨Z3644,Z7846,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4078 u12 12),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1358 u74 74),(R Z5466 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2361,Z6614,Z2361,Z2361⟩,⟨(R u57 Z3117 57),Z7351,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z618,(R (R Z4933 u12 12) u56 56),Z618,Z618⟩,⟨Z1529,Z5736,Z1529,Z1529⟩,⟨(R Z2537 u97 97),(R Z6810 u85 85),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3276,Z7561,Z3276,Z3276⟩⟩,⟨⟨(R u1 Z836 1),Z5076,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1815 u97 97),Z6084,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2700,(R Z6965 u85 85),Z2700,Z2700⟩,⟨Z3471,Z7729,Z3471,Z3471⟩⟩,⟨⟨(R u24 Z1099 24),(R Z5323 u56 56),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u121 Z2100 121),Z6381,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2902,(R (R Z7101 u71 71) u85 85),Z2902,Z2902⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5356,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2207,(R Z6438 u85 85),Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R Z7144 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u72 Z287 72),Z4366,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1396 27),Z5536,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2429,Z6701,Z2429,Z2429⟩,⟨Z3175,Z7388,Z3175,Z3175⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R (R Z4969 u12 12) u36 36),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u27 Z1565 27),(R Z5776 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2594,Z6869,Z2594,Z2594⟩,⟨Z3312,(R Z7606 u85 85),Z3312,Z3312⟩⟩,⟨⟨Z930,Z5119,Z930,Z930⟩,⟨(R u101 Z1895 101),(R Z6135 u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2778 u38 38),Z7011,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3546,Z7792,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3824,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z5378 u36 36) u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z2284 37),Z6522,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2979 121),(R Z7167 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4657 u56 56),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1447,(R Z5581 u56 56),Z1447,Z1447⟩,⟨(R u16 Z2445 16),(R (R Z6735 u71 71) u85 85),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3205,Z7513,Z3205,Z3205⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z5016 u12 12) u36 36),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u24 Z1621 24),Z5918,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2639,(R Z6892 u71 71),Z2639,Z2639⟩,⟨Z3359,(R Z7629 u85 85),Z3359,Z3359⟩⟩,⟨⟨(R u91 Z982 91),(R Z5179 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1973 37),(R Z6160 u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2824,Z7033,Z2824,Z2824⟩,⟨Z3591,Z7817,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5428,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2325,Z6590,Z2325,Z2325⟩,⟨Z3074,(R Z7324 u85 85),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4911 u12 12) u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1506,Z5662,Z1506,Z1506⟩,⟨(R (R Z2483 u80 80) u108 108),Z6776,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3253,Z7542,Z3253,Z3253⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R (R Z5043 u12 12) u56 56),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6026,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2679,Z6948,Z2679,Z2679⟩,⟨Z3417,Z7711,Z3417,Z3417⟩⟩,⟨⟨(R Z1040 u88 88),(R Z5270 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6280,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2856,(R Z7084 u71 71),Z2856,Z2856⟩,Z3651⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4130,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1378 91),(R Z5490 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,Z6621,Z2368,Z2368⟩,⟨(R u121 Z3136 121),Z7365,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z643,(R Z4943 u12 12),Z643,Z643⟩,⟨Z1535,(R Z5748 u56 56),Z1535,Z1535⟩,⟨Z2552,(R Z6816 u85 85),Z2552,Z2552⟩,⟨(R Z3285 u56 56),Z7566,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R u65 Z866 65),Z5082,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u98 Z1848 98),Z6094,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u37 Z2710 37),(R Z6969 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3488,Z7770,Z3488,Z3488⟩⟩,⟨⟨Z1103,Z5327,Z1103,Z1103⟩,⟨Z2117,Z6388,Z2117,Z2117⟩,⟨(R Z2910 u88 88),(R (R Z7105 u71 71) u85 85),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3747,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1108 24),Z5335,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u10 Z2136 10),Z6398,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z2930 121),(R Z7123 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4214 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1383 91),(R Z5504 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2380 u102 102),Z6660,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3144 121),Z7371,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z669,(R Z4955 u12 12),Z669,Z669⟩,⟨Z1541,(R Z5761 u36 36),Z1541,Z1541⟩,⟨(R u98 Z2573 98),Z6835,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3294,(R Z7584 u85 85),Z3294,Z3294⟩⟩,⟨⟨Z904,Z5087,Z904,Z904⟩,⟨(R u98 Z1857 98),(R Z6114 u71 71),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u101 Z2732 101),Z6989,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3496,Z7775,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z5364,Z1148,Z1148⟩,⟨(R u44 Z2224 44),(R Z6444 u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2947 57),(R Z7150 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4498 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1420 u12 12),(R Z5545 u36 36),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2434,Z6712,Z2434,Z2434⟩,⟨Z3192,Z7395,Z3192,Z3192⟩⟩,⟨⟨(R u16 Z687 16),(R Z4984 u12 12),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1585 91),(R Z5798 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2604,Z6875,Z2604,Z2604⟩,⟨Z3317,(R Z7611 u85 85),Z3317,Z3317⟩⟩,⟨⟨Z935,(R Z5144 u56 56),Z935,Z935⟩,⟨(R u101 Z1903 101),(R Z6140 u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2788,Z7022,Z2788,Z2788⟩,⟨Z3563,Z7804,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3837,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u24 Z1203 24),Z5400,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u37 Z2294 37),Z6530,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7172 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u10 Z478 10),Z4670,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1473,Z5605,Z1473,Z1473⟩,⟨(R u16 Z2450 16),(R Z6743 u71 71),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3210,Z7519,Z3210,Z3210⟩⟩,⟨⟨(R u16 Z727 16),(R Z5021 u12 12),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R Z1654 u88 88),Z5968,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2647,(R Z6898 u71 71),Z2647,Z2647⟩,⟨Z3378,Z7699,Z3378,Z3378⟩⟩,⟨⟨(R u24 Z1002 24),(R Z5204 u56 56),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1987 101),(R Z6168 u71 71),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2832,(R (R Z7055 u71 71) u85 85),Z2832,Z2832⟩,⟨Z3601,Z7837,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3881,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1307,Z5443,Z1307,Z1307⟩,⟨(R Z2350 u38 38),Z6598,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3103 u108 108),(R Z7330 u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4918 u12 12),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1516,(R Z5710 u36 36),Z1516,Z1516⟩,⟨(R u57 Z2490 57),Z6800,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3264,Z7553,Z3264,Z3264⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z5059,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R Z1787 u36 36),Z6048,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2686,Z6955,Z2686,Z2686⟩,⟨Z3445,Z7722,Z3445,Z3445⟩⟩,⟨⟨Z1065,Z5313,Z1065,Z1065⟩,⟨(R u72 Z2055 72),(R Z6350 u85 85),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2888,(R Z7091 u71 71),Z2888,Z2888⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3753,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1112,Z5339,Z1112,Z1112⟩,⟨Z2170,(R Z6416 u85 85),Z2170,Z2170⟩,⟨(R u121 Z2934 121),(R Z7127 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z247,Z4271,Z247,Z247⟩,⟨(R u91 Z1388 91),Z5518,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2399,Z6678,Z2399,Z2399⟩,⟨Z3158,Z7375,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z673 16),(R Z4959 u12 12),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1546,(R Z5766 u36 36),Z1546,Z1546⟩,⟨Z2580,Z6850,Z2580,Z2580⟩,⟨Z3301,(R Z7597 u85 85),Z3301,Z3301⟩⟩,⟨⟨Z913,Z5102,Z913,Z913⟩,⟨(R u37 Z1878 37),(R (R Z6120 u71 71) u85 85),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2748 u85 85),Z7003,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3517,Z7785,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3814,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1152 24),Z5370,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),Z6502,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,⟨(R u57 Z2953 57),(R Z7160 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R u72 (R Z400 u71 71) 72) u80 80) u88 88),Z4546,(R (R (R u72 (R Z400 u71 71) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u71 71) 72) u80 80) u88 88)⟩,⟨(R u91 Z1424 91),(R Z5550 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2438,Z6722,Z2438,Z2438⟩,⟨Z3198,(R Z7493 u85 85),Z3198,Z3198⟩⟩,⟨⟨Z691,(R (R Z5002 u12 12) u36 36),Z691,Z691⟩,⟨(R u91 Z1592 91),(R Z5849 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2618,Z6881,Z2618,Z2618⟩,⟨Z3339,(R Z7621 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z959,(R Z5152 u36 36),Z959,Z959⟩,⟨(R u37 Z1960 37),(R Z6150 u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2797,Z7026,Z2797,Z2797⟩,⟨Z3570,Z7808,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5415,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u101 Z2310 101),Z6572,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7312,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R u10 Z483 10) u12 12),Z4726,(R (R u10 Z483 10) u12 12),(R (R u10 Z483 10) u12 12)⟩,⟨(R Z1495 u85 85),(R Z5628 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6747 u71 71),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3233,Z7533,Z3233,Z3233⟩⟩,⟨⟨(R u16 Z733 16),(R Z5029 u12 12),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5996,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2662,Z6923,Z2662,Z2662⟩,⟨Z3385,Z7703,Z3385,Z3385⟩⟩,⟨⟨Z1013,(R Z5212 u36 36),Z1013,Z1013⟩,⟨(R Z2009 u71 71),(R Z6244 u85 85),(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨Z2837,(R Z7062 u71 71),Z2837,Z2837⟩,⟨Z3613,Z7842,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3891,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R Z1354 u74 74),Z5457,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2355 u38 38),Z6609,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3111 57),Z7348,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4926 u12 12),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1526,(R Z5728 u56 56),Z1526,Z1526⟩,⟨(R u121 Z2525 121),Z6804,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3270,Z7558,Z3270,Z3270⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R Z5069 u56 56),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R Z1812 u97 97),Z6068,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2692,(R Z6960 u85 85),Z2692,Z2692⟩,⟨Z3463,Z7726,Z3463,Z3463⟩⟩,⟨⟨(R u24 Z1096 24),(R Z5317 u36 36),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u57 Z2076 57),Z6370,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2896,(R (R Z7096 u71 71) u85 85),Z2896,Z2896⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1139,Z5346,Z1139,Z1139⟩,⟨(R u44 Z2177 44),(R Z6426 u85 85),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2938 121),(R Z7141 u71 71),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4330 u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1392 91),Z5530,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2414,Z6692,Z2414,Z2414⟩,⟨Z3172,Z7385,Z3172,Z3172⟩⟩,⟨⟨(R u10 Z677 10),(R Z4965 u12 12),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1559 27),(R Z5772 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2586 98),Z6858,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3308,(R Z7602 u85 85),Z3308,Z3308⟩⟩,⟨⟨Z922,Z5112,Z922,Z922⟩,⟨(R u37 Z1882 37),(R Z6128 u71 71),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7007,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3525,Z7789,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1164,(R Z5375 u36 36),Z1164,Z1164⟩,⟨Z2276,Z6515,Z2276,Z2276⟩,⟨(R u121 Z2976 121),(R Z7164 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88),(R Z4570 u36 36),(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u71 71) 72) u80 80) u88 88)⟩,⟨(R u91 Z1428 91),Z5569,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6729,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3202,(R Z7498 u85 85),Z3202,Z3202⟩⟩,⟨⟨Z717,(R Z5010 u12 12),Z717,Z717⟩,⟨Z1606,(R Z5869 u56 56),Z1606,Z1606⟩,⟨Z2630,(R Z6887 u71 71),Z2630,Z2630⟩,⟨Z3353,(R Z7625 u85 85),Z3353,Z3353⟩⟩,⟨⟨(R u91 Z971 91),(R Z5168 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1970 37),(R Z6155 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2804 u102 102),Z7030,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3579,Z7812,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5421 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2317 101),Z6584,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u44 Z3066 44),Z7317,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u27 Z532 27),(R Z4907 u12 12),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨Z1501,Z5656,Z1501,Z1501⟩,⟨Z2469,Z6773,Z2469,Z2469⟩,⟨Z3245,Z7537,Z3245,Z3245⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R Z5039 u12 12),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u98 Z1754 98),Z6018,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2675,Z6930,Z2675,Z2675⟩,⟨Z3412,Z7708,Z3412,Z3412⟩⟩,⟨⟨(R Z1036 u88 88),(R Z5231 u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6270,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2853,(R Z7066 u71 71),Z2853,Z2853⟩,⟨Z3645,Z7848,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z4082 u12 12) u36 36),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u27 Z1364 27),(R (R Z5469 u36 36) u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2362,Z6616,Z2362,Z2362⟩,⟨(R u57 Z3118 57),Z7352,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z639,(R Z4938 u12 12),Z639,Z639⟩,⟨Z1530,Z5745,Z1530,Z1530⟩,⟨Z2541,(R Z6812 u85 85),Z2541,Z2541⟩,⟨Z3277,Z7562,Z3277,Z3277⟩⟩,⟨⟨(R u1 Z840 1),Z5077,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1817 u97 97),Z6086,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u37 Z2703 37),(R Z6966 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3472,Z7730,Z3472,Z3472⟩⟩,⟨⟨Z1100,Z5324,Z1100,Z1100⟩,⟨(R u121 Z2102 121),Z6385,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2907 u88 88),(R (R Z7102 u71 71) u85 85),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5357,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),(R Z6440 u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2942 121),(R Z7146 u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4374,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u27 Z1398 27),Z5537,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2430,Z6702,Z2430,Z2430⟩,⟨Z3178,Z7389,Z3178,Z3178⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z4972 u12 12),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u27 Z1566 27),(R (R Z5779 u36 36) u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2595,Z6870,Z2595,Z2595⟩,⟨Z3313,(R Z7607 u85 85),Z3313,Z3313⟩⟩,⟨⟨Z931,(R Z5123 u56 56),Z931,Z931⟩,⟨(R u101 Z1896 101),(R Z6136 u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7012,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3547,Z7794,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z5379 u36 36),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u37 Z2285 37),Z6524,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2980 121),(R Z7168 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4658 u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1455,(R Z5582 u56 56),Z1455,Z1455⟩,⟨(R u44 Z2446 44),(R Z6737 u71 71),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3206,Z7514,Z3206,Z3206⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R (R Z5017 u12 12) u36 36) u56 56),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u16 Z1622 16),Z5954,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2641,(R Z6893 u71 71),Z2641,Z2641⟩,⟨Z3372,(R Z7630 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z989,(R Z5187 u56 56),Z989,Z989⟩,⟨(R u37 Z1974 37),(R Z6161 u71 71),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2827 u56 56),Z7034,(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3593,Z7833,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5430,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2329,Z6591,Z2329,Z2329⟩,⟨(R Z3099 u108 108),(R Z7326 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4912 u12 12),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1507,(R Z5683 u56 56),Z1507,Z1507⟩,⟨(R (R Z2484 u80 80) u108 108),Z6777,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3258,Z7543,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z5047 u12 12) u56 56),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6030 u71 71),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2680,Z6950,Z2680,Z2680⟩,⟨Z3418,Z7718,Z3418,Z3418⟩⟩,⟨⟨(R Z1041 u88 88),(R Z5271 u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2045,Z6282,Z2045,Z2045⟩,⟨Z2857,(R Z7086 u71 71),Z2857,Z2857⟩,Z3661⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4150 u36 36),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1379 91),Z5491,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2374,Z6622,Z2374,Z2374⟩,⟨(R u121 Z3137 121),Z7366,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z644,(R Z4946 u12 12),Z644,Z644⟩,⟨Z1536,(R Z5749 u56 56),Z1536,Z1536⟩,⟨Z2554,Z6830,Z2554,Z2554⟩,⟨(R Z3288 u56 56),(R Z7579 u85 85),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z878 u85 85),Z5083,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1850,Z6096,Z1850,Z1850⟩,⟨(R u37 Z2716 37),(R Z6970 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3489,Z7771,Z3489,Z3489⟩⟩,⟨⟨Z1104,Z5329,Z1104,Z1104⟩,⟨(R u44 Z2118 44),Z6390,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2911 u88 88),(R (R Z7106 u71 71) u85 85),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1109 24),(R Z5336 u56 56),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u98 Z2148 98),(R Z6405 u85 85),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2931 121),(R Z7124 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4254,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1384 91),Z5509,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2381 u102 102),Z6662,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3149 121),Z7372,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z670,(R (R Z4956 u12 12) u36 36),Z670,Z670⟩,⟨Z1542,(R Z5763 u36 36),Z1542,Z1542⟩,⟨Z2574,Z6836,Z2574,Z2574⟩,⟨Z3298,(R Z7585 u85 85),Z3298,Z3298⟩⟩,⟨⟨Z906,Z5088,Z906,Z906⟩,⟨(R u98 Z1860 98),(R Z6115 u71 71),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u101 Z2734 101),Z6990,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3498,Z7782,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1149 24),Z5366,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u44 Z2226 44),(R Z6446 u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2950 57),(R Z7151 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z324 u8 8),Z4526,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1421 91),(R Z5546 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,(R Z6713 u71 71),Z2435,Z2435⟩,⟨Z3193,Z7397,Z3193,Z3193⟩⟩,⟨⟨(R u10 Z688 10),(R Z4991 u12 12),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1586 91),(R Z5819 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2607,Z6876,Z2607,Z2607⟩,⟨Z3319,(R Z7618 u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u27 Z941 27),Z5146,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z6145 u71 71),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2790,Z7023,Z2790,Z2790⟩,⟨Z3564,Z7805,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3839,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 Z1206 24),(R Z5404 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u37 Z2296 37),Z6531,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7307 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R u10 Z480 10) u12 12),(R Z4710 u56 56),(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,⟨Z1476,Z5606,Z1476,Z1476⟩,⟨(R u16 Z2451 16),(R Z6744 u71 71),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3211,Z7520,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z728 16),(R Z5022 u12 12),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5974,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2649,(R Z6899 u71 71),Z2649,Z2649⟩,⟨Z3380,Z7700,Z3380,Z3380⟩⟩,⟨⟨Z1005,Z5205,Z1005,Z1005⟩,⟨(R u101 Z1995 101),Z6238,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2833,(R Z7057 u71 71),Z2833,Z2833⟩,⟨Z3602,Z7838,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3882,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u10 Z1324 10),Z5452,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2351 u38 38),Z6600,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3105,(R Z7331 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z558 91),(R Z4920 u12 12),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1518,(R (R Z5713 u36 36) u56 56),Z1518,Z1518⟩,⟨(R u121 Z2516 121),Z6801,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7554,Z3265,Z3265⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z5060,(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R Z1788 u36 36),(R Z6050 u85 85),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2688,Z6956,Z2688,Z2688⟩,⟨Z3446,Z7723,Z3446,Z3446⟩⟩,⟨⟨Z1066,Z5314,Z1066,Z1066⟩,⟨(R u72 Z2056 72),(R Z6351 u85 85),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2890,(R Z7092 u71 71),Z2890,Z2890⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3754,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1113,Z5340,Z1113,Z1113⟩,⟨(R u44 Z2171 44),(R Z6418 u85 85),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2935 121),(R Z7137 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4274 u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1389 91),Z5519,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,Z6680,Z2404,Z2404⟩,⟨Z3166,Z7376,Z3166,Z3166⟩⟩,⟨⟨(R u16 Z674 16),(R (R Z4962 u12 12) u56 56),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1548,(R Z5769 u36 36),Z1548,Z1548⟩,⟨(R u98 Z2581 98),Z6851,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3303,(R Z7599 u85 85),Z3303,Z3303⟩⟩,⟨⟨Z916,Z5104,Z916,Z916⟩,⟨(R u37 Z1879 37),(R Z6125 u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,Z7004,Z2753,Z2753⟩,⟨Z3519,Z7786,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨(R u24 Z1154 24),Z5371,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u44 (R (R Z2247 u12 12) u36 36) 44),Z6504,(R u44 (R (R Z2247 u12 12) u36 36) 44),(R u44 (R (R Z2247 u12 12) u36 36) 44)⟩,⟨(R u121 Z2973 121),(R Z7161 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u72 (R Z401 u71 71) 72) u80 80),Z4550,(R (R u72 (R Z401 u71 71) 72) u80 80),(R (R u72 (R Z401 u71 71) 72) u80 80)⟩,⟨(R u91 Z1425 91),Z5559,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u16 Z2439 16),Z6723,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3199,(R Z7495 u85 85),Z3199,Z3199⟩⟩,⟨⟨Z705,(R Z5005 u12 12),Z705,Z705⟩,⟨(R u91 Z1596 91),(R Z5853 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2620,Z6882,Z2620,Z2620⟩,⟨Z3341,(R Z7622 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z964 91),(R (R Z5153 u36 36) u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1961 37),(R Z6152 u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2800 u102 102),Z7027,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3572,Z7809,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5416,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u101 Z2311 101),Z6577,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7314,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z484 10),(R Z4904 u12 12),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1498 u85 85),(R Z5634 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u16 Z2455 16),Z6765,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3234,Z7534,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z734 16),(R Z5033 u12 12),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5998,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6926,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3386,Z7704,Z3386,Z3386⟩⟩,⟨⟨Z1018,Z5214,Z1018,Z1018⟩,⟨Z2011,Z6250,Z2011,Z2011⟩,⟨Z2840,(R Z7063 u71 71),Z2840,Z2840⟩,⟨Z3620,Z7843,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4051 u12 12),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1356 u74 74),Z5462,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2356,Z6611,Z2356,Z2356⟩,⟨(R u57 Z3112 57),Z7349,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4927 u12 12) u36 36),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1527,(R Z5734 u56 56),Z1527,Z1527⟩,⟨(R u121 Z2529 121),(R Z6807 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3271,Z7559,Z3271,Z3271⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z5073,(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R Z1813 u97 97),Z6070,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2693,(R Z6962 u85 85),Z2693,Z2693⟩,⟨Z3469,Z7727,Z3469,Z3469⟩⟩,⟨⟨(R u24 Z1097 24),Z5320,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u121 Z2093 121),Z6372,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2897,(R (R Z7098 u71 71) u85 85),Z2897,Z2897⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z5350,Z1140,Z1140⟩,⟨(R u44 Z2179 44),(R Z6434 u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2939 121),(R Z7142 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4354 u56 56),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1393 91),(R Z5532 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,Z6694,Z2415,Z2415⟩,⟨Z3173,Z7386,Z3173,Z3173⟩⟩,⟨⟨(R u10 Z678 10),(R Z4966 u12 12),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1560 27),(R Z5774 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u98 Z2587 98),Z6860,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3310,(R Z7603 u85 85),Z3310,Z3310⟩⟩,⟨⟨Z924,Z5116,Z924,Z924⟩,⟨(R u37 Z1885 37),(R Z6133 u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7008,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3543,Z7790,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3821,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1174,(R Z5376 u36 36),Z1174,Z1174⟩,⟨(R u37 Z2278 37),Z6516,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2977 121),(R Z7165 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4578 u36 36),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u91 Z1429 91),Z5578,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2443,(R Z6732 u71 71),Z2443,Z2443⟩,⟨Z3203,(R Z7499 u85 85),Z3203,Z3203⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z5013 u12 12) u36 36),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5870 u56 56),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2632,(R (R Z6888 u71 71) u85 85),Z2632,Z2632⟩,⟨Z3355,(R Z7627 u85 85),Z3355,Z3355⟩⟩,⟨⟨(R u91 Z977 91),(R Z5174 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1971 37),(R Z6156 u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2805 u102 102),Z7031,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3586,Z7813,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5424,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),Z6586,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u44 Z3069 44),(R Z7321 u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4908 u12 12),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1503,Z5660,Z1503,Z1503⟩,⟨Z2475,Z6774,Z2475,Z2475⟩,⟨Z3247,Z7540,Z3247,Z3247⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z5040 u12 12),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6021,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2677,Z6931,Z2677,Z2677⟩,⟨Z3413,Z7709,Z3413,Z3413⟩⟩,⟨⟨(R Z1037 u88 88),Z5261,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6272,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2854,(R Z7067 u71 71),Z2854,Z2854⟩,⟨Z3647,Z7849,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4083 u12 12) u36 36),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u27 Z1371 27),(R Z5470 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2365,Z6618,Z2365,Z2365⟩,⟨(R u57 Z3123 57),Z7362,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z640,(R Z4941 u12 12),Z640,Z640⟩,⟨Z1533,Z5746,Z1533,Z1533⟩,⟨Z2542,(R Z6813 u85 85),Z2542,Z2542⟩,⟨Z3280,Z7563,Z3280,Z3280⟩⟩,⟨⟨(R u1 Z842 1),(R Z5078 u36 36),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u98 Z1845 98),Z6090,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u37 Z2706 37),(R Z6967 u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3473,Z7731,Z3473,Z3473⟩⟩,⟨⟨Z1101,Z5325,Z1101,Z1101⟩,⟨(R u121 Z2106 121),Z6386,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2908 u88 88),(R (R Z7103 u71 71) u85 85),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5361,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),(R Z6441 u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2943 121),(R Z7147 u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z320,Z4378,Z320,Z320⟩,⟨(R u27 Z1399 27),(R Z5538 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2431,Z6704,Z2431,Z2431⟩,⟨Z3180,Z7390,Z3180,Z3180⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R (R Z4975 u12 12) u56 56),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u27 Z1571 27),(R Z5780 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2597,Z6871,Z2597,Z2597⟩,⟨Z3314,(R Z7608 u85 85),Z3314,Z3314⟩⟩,⟨⟨Z932,Z5127,Z932,Z932⟩,⟨(R u101 Z1897 101),(R Z6137 u71 71),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2780,Z7013,Z2780,Z2780⟩,⟨Z3548,Z7795,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z5390,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u37 Z2287 37),Z6525,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2981 121),(R Z7169 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4659 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1456,Z5584,Z1456,Z1456⟩,⟨(R u44 Z2447 44),(R Z6739 u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3207,Z7516,Z3207,Z3207⟩⟩,⟨⟨Z724,(R (R Z5018 u12 12) u36 36),Z724,Z724⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5958 u71 71),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2642,(R Z6895 u71 71),Z2642,Z2642⟩,⟨Z3373,(R Z7631 u85 85),Z3373,Z3373⟩⟩,⟨⟨(R u24 Z990 24),(R Z5188 u56 56),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1983,(R Z6162 u71 71),Z1983,Z1983⟩,⟨(R Z2829 u56 56),Z7035,(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3596,Z7834,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5431,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2335,Z6592,Z2335,Z2335⟩,⟨Z3100,(R Z7327 u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z550 91),(R Z4913 u12 12),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1510,(R Z5689 u56 56),Z1510,Z1510⟩,⟨(R Z2485 u80 80),(R Z6793 u85 85),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3259,Z7544,Z3259,Z3259⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z5051 u12 12) u56 56),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6032 u71 71),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2681,Z6951,Z2681,Z2681⟩,⟨Z3420,Z7719,Z3420,Z3420⟩⟩,⟨⟨Z1044,(R (R Z5273 u36 36) u56 56),Z1044,Z1044⟩,⟨(R u72 Z2046 72),Z6285,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2858,(R Z7087 u71 71),Z2858,Z2858⟩,Z3663⟩⟩,⟨⟨⟨Z191,Z4178,Z191,Z191⟩,⟨(R u91 Z1380 91),Z5493,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2376 u102 102),Z6624,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3138 121),Z7367,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z665,(R (R Z4948 u12 12) u56 56),Z665,Z665⟩,⟨Z1538,Z5750,Z1538,Z1538⟩,⟨Z2559,Z6831,Z2559,Z2559⟩,⟨(R Z3289 u56 56),(R Z7580 u85 85),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z883,(R Z5084 u56 56),Z883,Z883⟩,⟨Z1851,Z6098,Z1851,Z1851⟩,⟨(R u37 Z2720 37),Z6983,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3491,Z7772,Z3491,Z3491⟩⟩,⟨⟨Z1105,(R Z5330 u36 36),Z1105,Z1105⟩,⟨(R u10 Z2124 10),Z6392,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z2926 57),(R Z7119 u71 71),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3750,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1110 24),Z5337,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u98 Z2160 98),(R Z6406 u85 85),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2932 121),(R Z7125 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4258,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1385 91),Z5510,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2382,Z6665,Z2382,Z2382⟩,⟨(R u121 Z3150 121),Z7373,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z671,(R Z4957 u12 12),Z671,Z671⟩,⟨Z1543,(R (R Z5764 u36 36) u56 56),Z1543,Z1543⟩,⟨(R u98 Z2577 98),Z6837,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3299,(R Z7586 u85 85),Z3299,Z3299⟩⟩,⟨⟨Z908,Z5091,Z908,Z908⟩,⟨Z1863,(R Z6116 u71 71),Z1863,Z1863⟩,⟨(R u101 Z2738 101),Z6991,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3512,Z7783,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1150 24),Z5367,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u44 Z2229 44),Z6498,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2951 57),(R Z7158 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z326,(R Z4538 u56 56),Z326,Z326⟩,⟨(R u91 Z1422 91),(R (R Z5547 u36 36) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2436 44),Z6717,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3194,(R Z7490 u85 85),Z3194,Z3194⟩⟩,⟨⟨(R u10 Z689 10),(R Z4995 u12 12),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1590 91),(R Z5847 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2613,Z6878,Z2613,Z2613⟩,⟨Z3321,(R Z7619 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u27 Z945 27),(R Z5149 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1958,(R Z6146 u71 71),Z1958,Z1958⟩,⟨Z2792,Z7024,Z2792,Z2792⟩,⟨Z3566,Z7806,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R u24 Z1212 24),(R Z5408 u56 56),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u101 Z2304 101),Z6532,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7309,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R u10 Z481 10) u12 12),(R Z4714 u56 56),(R (R u10 Z481 10) u12 12),(R (R u10 Z481 10) u12 12)⟩,⟨Z1483,Z5607,Z1483,Z1483⟩,⟨(R u44 Z2452 44),(R Z6745 u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3219,Z7521,Z3219,Z3219⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z5025 u12 12) u56 56),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5978 u85 85),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2651,(R Z6900 u71 71),Z2651,Z2651⟩,⟨Z3382,Z7701,Z3382,Z3382⟩⟩,⟨⟨(R u24 Z1007 24),Z5208,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u101 Z1996 101),Z6240,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2834,(R Z7059 u71 71),Z2834,Z2834⟩,⟨Z3603,Z7839,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3883,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1329,(R Z5454 u36 36),Z1329,Z1329⟩,⟨(R Z2353 u38 38),Z6606,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3106 57),Z7344,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z4922 u12 12),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1521,(R Z5714 u36 36),Z1521,Z1521⟩,⟨(R u121 Z2519 121),Z6802,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3267,Z7555,Z3267,Z3267⟩⟩,⟨⟨(R u16 (R Z800 u12 12) 16),(R Z5063 u36 36),(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨Z1799,(R Z6052 u85 85),Z1799,Z1799⟩,⟨Z2690,Z6957,Z2690,Z2690⟩,⟨Z3447,Z7724,Z3447,Z3447⟩⟩,⟨⟨Z1067,Z5315,Z1067,Z1067⟩,⟨(R u72 Z2057 72),(R Z6352 u85 85),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2891,(R Z7093 u71 71),Z2891,Z2891⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z5341,Z1114,Z1114⟩,⟨(R u44 Z2172 44),(R Z6420 u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2936 121),(R Z7139 u71 71),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4314,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1390 91),Z5521,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,Z6682,Z2406,Z2406⟩,⟨Z3167,Z7383,Z3167,Z3167⟩⟩,⟨⟨(R u16 Z675 16),(R Z4963 u12 12),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1549,(R (R Z5770 u36 36) u56 56),Z1549,Z1549⟩,⟨(R u98 Z2583 98),Z6852,(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3304,(R Z7600 u85 85),Z3304,Z3304⟩⟩,⟨⟨Z920,(R Z5105 u36 36),Z920,Z920⟩,⟨(R u37 Z1880 37),(R Z6126 u71 71),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2762,Z7005,Z2762,Z2762⟩,⟨Z3521,Z7787,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1156 24),Z5372,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),Z6513,(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,⟨(R u121 Z2974 121),(R Z7162 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u88 88),(R Z4562 u36 36),(R (R u72 (R Z402 u71 71) 72) u88 88),(R (R u72 (R Z402 u71 71) 72) u88 88)⟩,⟨(R u91 Z1426 91),(R Z5562 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2440 44),Z6725,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3200,(R Z7496 u85 85),Z3200,Z3200⟩⟩,⟨⟨Z706,(R (R Z5008 u12 12) u56 56),Z706,Z706⟩,⟨(R u91 Z1597 91),(R Z5857 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,Z6883,Z2623,Z2623⟩,⟨Z3351,(R Z7623 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z967 91),(R Z5154 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1962 37),(R Z6153 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2802 u102 102),Z7028,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3574,Z7810,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z5417,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u101 Z2313 101),Z6578,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7315,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R u10 Z485 10) u12 12),(R Z4905 u12 12),(R (R u10 Z485 10) u12 12),(R (R u10 Z485 10) u12 12)⟩,⟨(R Z1499 u85 85),Z5636,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2463,(R Z6766 u85 85),Z2463,Z2463⟩,⟨Z3239,Z7535,Z3239,Z3239⟩⟩,⟨⟨Z739,(R Z5035 u12 12),Z739,Z739⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6014,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6927,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3388,Z7706,Z3388,Z3388⟩⟩,⟨⟨Z1029,(R Z5218 u56 56),Z1029,Z1029⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6262,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2842,(R Z7064 u71 71),Z2842,Z2842⟩,⟨Z3642,Z7844,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4054 u12 12),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1357 u74 74),(R Z5465 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2358,Z6612,Z2358,Z2358⟩,⟨(R u57 Z3116 57),Z7350,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R Z4930 u12 12),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1528,Z5735,Z1528,Z1528⟩,⟨(R u121 Z2532 121),(R Z6809 u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3274,Z7560,Z3274,Z3274⟩⟩,⟨⟨Z830,Z5075,Z830,Z830⟩,⟨(R Z1814 u97 97),Z6082,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2698,(R Z6963 u85 85),Z2698,Z2698⟩,⟨Z3470,Z7728,Z3470,Z3470⟩⟩,⟨⟨(R u24 Z1098 24),Z5321,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u121 Z2096 121),Z6378,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2899,(R (R Z7099 u71 71) u85 85),Z2899,Z2899⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1141,Z5352,Z1141,Z1141⟩,⟨Z2196,(R Z6436 u85 85),Z2196,Z2196⟩,⟨(R u121 Z2940 121),(R Z7143 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u72 Z285 72),Z4358,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u27 Z1395 27),Z5535,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2418,Z6698,Z2418,Z2418⟩,⟨Z3174,Z7387,Z3174,Z3174⟩⟩,⟨⟨Z680,(R Z4968 u12 12),Z680,Z680⟩,⟨(R u27 Z1564 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2589,Z6861,Z2589,Z2589⟩,⟨Z3311,(R Z7604 u85 85),Z3311,Z3311⟩⟩,⟨⟨Z925,(R Z5117 u36 36),Z925,Z925⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6134 u71 71),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7010,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3545,Z7791,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z5377 u36 36),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u37 Z2281 37),Z6518,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2978 121),(R Z7166 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z406,(R Z4633 u56 56),Z406,Z406⟩,⟨(R u91 Z1430 91),Z5579,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u16 Z2444 16),(R Z6734 u71 71),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3204,(R Z7500 u85 85),Z3204,Z3204⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z5014 u12 12) u36 36),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u24 (R u16 Z1620 16) 24),(R Z5871 u56 56),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2636,(R Z6890 u71 71),Z2636,Z2636⟩,⟨Z3357,(R Z7628 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u91 Z980 91),Z5178,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1972 37),(R Z6158 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,Z7032,Z2806,Z2806⟩,⟨Z3589,Z7815,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5426,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2322 101),Z6589,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3072 44),(R Z7323 u85 85),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4910 u12 12),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1504,Z5661,Z1504,Z1504⟩,⟨(R Z2482 u108 108),Z6775,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3251,Z7541,Z3251,Z3251⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z5041 u12 12),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6022,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2678,(R Z6946 u85 85),Z2678,Z2678⟩,⟨Z3415,Z7710,Z3415,Z3415⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5264 u56 56),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6278,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2855,(R (R Z7082 u71 71) u85 85),Z2855,Z2855⟩,⟨Z3649,Z7852,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4094 u12 12),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1377 27),Z5481,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,Z6620,Z2367,Z2367⟩,⟨(R u121 Z3132 121),Z7364,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z642,(R (R Z4942 u12 12) u36 36),Z642,Z642⟩,⟨Z1534,(R Z5747 u56 56),Z1534,Z1534⟩,⟨Z2548,(R Z6814 u85 85),Z2548,Z2548⟩,⟨Z3283,Z7564,Z3283,Z3283⟩⟩,⟨⟨(R u65 Z859 65),Z5081,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u98 Z1847 98),Z6093,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u37 Z2708 37),(R Z6968 u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3475,Z7732,Z3475,Z3475⟩⟩,⟨⟨Z1102,Z5326,Z1102,Z1102⟩,⟨(R Z2112 u97 97),Z6387,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R Z2909 u88 88),(R (R Z7104 u71 71) u85 85),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5362,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),(R Z6442 u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2944 121),(R Z7148 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4382 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1401 27),Z5540,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2432,Z6706,Z2432,Z2432⟩,⟨Z3181,Z7391,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z685 16),(R Z4977 u12 12),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1580 91),(R (R Z5783 u36 36) u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2600,Z6872,Z2600,Z2600⟩,⟨Z3315,(R Z7609 u85 85),Z3315,Z3315⟩⟩,⟨⟨Z933,(R Z5138 u36 36),Z933,Z933⟩,⟨(R u101 Z1901 101),(R Z6138 u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2784,Z7014,Z2784,Z2784⟩,⟨Z3550,Z7796,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3833,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z5393 u56 56),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u37 Z2290 37),Z6526,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2982 121),(R Z7170 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4662,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1469,Z5591,Z1469,Z1469⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z6740 u71 71),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3208,Z7517,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z725 16),(R (R Z5019 u12 12) u36 36),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z5960 u71 71),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2644,(R Z6896 u71 71),Z2644,Z2644⟩,⟨Z3375,(R Z7632 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u24 Z1000 24),Z5191,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1985 101),(R Z6164 u71 71),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2830 u56 56),Z7036,(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3598,Z7835,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3879,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5432,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2341,Z6593,Z2341,Z2341⟩,⟨(R Z3101 u108 108),(R Z7328 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4914 u12 12),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1513,Z5691,Z1513,Z1513⟩,⟨(R (R Z2486 u80 80) u108 108),Z6795,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3260,Z7545,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z5052 u12 12) u56 56),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨Z2684,Z6953,Z2684,Z2684⟩,⟨Z3441,Z7720,Z3441,Z3441⟩⟩,⟨⟨Z1053,(R Z5274 u36 36),Z1053,Z1053⟩,⟨(R u72 Z2047 72),Z6286,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2886,(R Z7089 u71 71),Z2886,Z2886⟩,Z3665⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4198,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1381 91),Z5496,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2377 u102 102),Z6626,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3142 121),Z7368,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z666,(R Z4952 u12 12),Z666,Z666⟩,⟨Z1539,Z5751,Z1539,Z1539⟩,⟨(R Z2565 u34 34),Z6833,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3292,(R Z7582 u85 85),Z3292,Z3292⟩⟩,⟨⟨Z898,Z5085,Z898,Z898⟩,⟨Z1854,(R Z6106 u71 71),Z1854,Z1854⟩,⟨Z2722,Z6986,Z2722,Z2722⟩,⟨Z3493,Z7773,Z3493,Z3493⟩⟩,⟨⟨(R u24 Z1106 24),Z5333,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6393,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u57 Z2927 57),(R Z7120 u71 71),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34459 ok34459)
