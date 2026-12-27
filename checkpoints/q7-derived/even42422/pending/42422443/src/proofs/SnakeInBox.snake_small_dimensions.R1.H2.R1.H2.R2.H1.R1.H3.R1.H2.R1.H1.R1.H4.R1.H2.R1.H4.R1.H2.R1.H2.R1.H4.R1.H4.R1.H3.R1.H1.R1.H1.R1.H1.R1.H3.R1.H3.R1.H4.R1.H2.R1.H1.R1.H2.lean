import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s38669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (node (lf 8560118009301034123400) (lf 8265105209906579554348) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302181903) (lf 1153057308252569680) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452463) (lf 9445723842328297963546) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593097067773902854) (lf 1116985075893731368) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 516153) (lf 9371954901322555981888) (lf 516153) (lf 516153)) (node (lf 8120967193) (lf 8707754990291166740488) (lf 8120967193) (lf 8120967193)) (node (lf 8389615723) (lf 8191345257408394657840) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253513) (lf 94568200896536) (lf 1253513) (lf 1253513)) (node (lf 35738221912093) (lf 990866692798906376) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161129118) (lf 7305757406889440149516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 8781713156148537688168) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1843359) (lf 125354795368476) (lf 1843359) (lf 1843359)) (node (lf 1728707) (lf 12617441340) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 8781496933888400261134) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440941))) (node (node (node (lf 73733) (lf 3482023) (lf 73733) (lf 73733)) (node (lf 34637904994319) (lf 105564793733166) (lf 34637904994319) (lf 34637904994319)) (node (lf 184724396580942) (lf 6936606350433440595976) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056439) (lf 108864268189756) (lf 2056439) (lf 2056439))) (node (node (lf 14027202701) (lf 1135009370007896122) (lf 14027202701) (lf 14027202701)) (node (lf 1466519) (lf 1117015866312949856) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 8781650052977196253192) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 8117504250012521594950) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8043618172539877081226) (lf 900812294920142876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472885) (lf 990868890009886732) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345490653) (lf 8781587004781436207116) (lf 141302345490653) (lf 141302345490653)) (lf 141304358969537)) (node (node (lf 11611218083) (lf 123155906297886) (lf 11611218083) (lf 11611218083)) (node (lf 127008023044231) (lf 15838576691) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899593) (lf 8560280120191559106574) (lf 136904835899593) (lf 136904835899593)) (lf 3277117))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 13423247412) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 8781289765007005958152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564533) (lf 122059750096976) (lf 7852564533) (lf 7852564533))) (node (node (lf 14295474323) (lf 1008922874092453972) (lf 14295474323) (lf 14295474323)) (node (lf 12416622761) (lf 123159664394326) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218701) (lf 8559928838321111941132) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224653501) (lf 8781713137456840015942) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286285) (lf 9297942725255005323292) (lf 1286285) (lf 1286285)) (node (lf 4228341791) (lf 1112492471583473678) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 84671925010446) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 2751782947) (lf 1117002670025932840) (lf 2751782947) (lf 2751782947)) (node (lf 876623) (lf 1112519961656279088) (lf 876623) (lf 876623)) (node (lf 16846266603) (lf 108861986488346) (lf 16846266603) (lf 16846266603)) (lf 3227975))) (node (node (node (lf 106507) (lf 1116976279800709144) (lf 106507) (lf 106507)) (node (lf 434227) (lf 1144024268998164538) (lf 434227) (lf 434227)) (node (lf 118211661586583) (lf 140746616209416) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089207) (lf 140753058660456) (lf 2089207) (lf 2089207))) (node (node (lf 10671562903) (lf 15302418532) (lf 10671562903) (lf 10671562903)) (node (lf 1126003273486450842) (lf 806221308240166920) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105785658228184424664186958) (lf 103363488743436) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985967) (lf 9445804936808404729936) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10551960982613777367054) (lf 9150449837458353291292) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 70922862567473) (lf 12013748250) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008067021611234) (lf 127552879132686) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326223)) (node (node (lf 31339370061833) (lf 7084387488397454164012) (lf 31339370061833) (lf 31339370061833)) (node (lf 1794187) (lf 990906273405468723) (lf 1794187) (lf 1794187)) (node (lf 139104127590573) (lf 8707709964190497603610) (lf 139104127590573) (lf 139104127590573)) (lf 3227993)))) (node (node (node (node (lf 9518673074317735018500) (lf 3539303) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 59926672416781) (lf 9298167914032467279916) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448519) (lf 1112516666208354398) (lf 14027448519) (lf 14027448519)) (node (lf 1076488969238724782) (lf 8707908122574102265882) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11745353871) (lf 11543863340) (lf 11745353871) (lf 11745353871)) (node (lf 516119) (lf 139650862661696) (lf 516119) (lf 516119)) (node (lf 6241869851) (lf 8191291192222633558024) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 8560289146082511536176) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269787) (lf 13423018008) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 806222408020246540) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338141) (lf 8781496932788888633356) (lf 6510338141) (lf 6510338141)) (lf 70926889590881)) (node (node (lf 1843357) (lf 139648446742556) (lf 1843357) (lf 1843357)) (node (lf 21744091140) (lf 16577511494) (lf 21744091140) (lf 21744091140)) (node (lf 66527500755045) (lf 8191246159524894654478) (lf 66527500755045) (lf 66527500755045)) (lf 3211569))) (node (node (node (lf 4764803079) (lf 3473779) (lf 4764803079) (lf 4764803079)) (node (lf 11142112670088899641358) (lf 123156980039726) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 22549364817) (lf 8190984947447971807240) (lf 22549364817) (lf 22549364817)) (node (lf 2056403) (lf 127555966140476) (lf 2056403) (lf 2056403))) (node (node (lf 1712305) (lf 116561655455828) (lf 1712305) (lf 1712305)) (node (lf 1368215) (lf 15302459492) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 9445777875628221857800) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658419804) (lf 8781587036667273412678) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569883) (lf 6862963500321660567580) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971869) (lf 1112516660705427468) (lf 139100905971869) (lf 139100905971869)) (node (lf 17248821471) (lf 8707854071681992327180) (lf 17248821471) (lf 17248821471)) (lf 141304224555201)) (node (node (lf 15369347235) (lf 94569274638376) (lf 15369347235) (lf 15369347235)) (node (lf 8486466157489704943750) (lf 15973376110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425608) (lf 8560289127390813863950) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408193))) (node (node (node (lf 9740061028098481635332) (lf 3309953) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416622121) (lf 8265105214304626065460) (lf 35737416622121) (lf 35737416622121)) (node (lf 761941) (lf 7674539163777948139528) (lf 761941) (lf 761941)) (node (lf 16712114357) (lf 140751448047696) (lf 16712114357) (lf 16712114357))) (node (node (lf 14295670937) (lf 1117009268907638868) (lf 14295670937) (lf 14295670937)) (node (lf 12953526425) (lf 138553498501216) (lf 12953526425) (lf 12953526425)) (node (lf 8265136760400524181660) (lf 84671790792716) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664395965) (lf 8707854109065387671632) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832345229) (lf 8264952078723155656732) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 936847138313863182) (lf 12953575599) (lf 12953575599)) (node (lf 7315693667) (lf 7674539167076483022862) (lf 7315693667) (lf 7315693667)) (lf 3326217)) (node (node (lf 6912598055) (lf 125355600674856) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 936857579513495603) (lf 1695949) (lf 1695949)) (node (lf 1941613) (lf 127553684439066) (lf 1941613) (lf 1941613)) (lf 3162443))) (node (node (node (lf 1171595) (lf 963856091493089308) (lf 1171595) (lf 1171595)) (node (lf 1482931) (lf 138550948364346) (lf 1482931) (lf 1482931)) (node (lf 1108003719927611542) (lf 8191147077034557440008) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658034793) (lf 7674737344151785357360) (lf 8658034793) (lf 8658034793))) (node (node (lf 14429642899) (lf 16912572540) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026797) (lf 9127223304) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658223678075989245982) (lf 122055186694156) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304358756543) (lf 9445732885811436437596) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966579355) (lf 13423050780) (lf 14966579355) (lf 14966579355)) (node (lf 11806492703664571351088) (lf 990876586591281178) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 108203214755541699262988326) (lf 7305703364793423233038) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391773)) (node (node (lf 11879653543) (lf 900825490133614636) (lf 11879653543) (lf 11879653543)) (node (lf 15906513101) (lf 999913478498795600) (lf 15906513101) (lf 15906513101)) (node (lf 1135037413930598572) (lf 8191246166121964421146) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3277149)))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (node (lf 15906250925) (lf 139649520484396) (lf 15906250925) (lf 15906250925)) (node (lf 16040714439) (lf 1062977062656868403) (lf 16040714439) (lf 16040714439)) (node (lf 958515) (lf 108863462883376) (lf 958515) (lf 958515))) (node (node (lf 11879440521) (lf 837768496066019380) (lf 11879440521) (lf 11879440521)) (node (lf 93696104730989123072213014) (lf 1008922878186094676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 9445669789237164769288) (lf 14967087323) (lf 14967087323)) (node (lf 17114816747) (lf 8781713125362212110384) (lf 17114816747) (lf 17114816747))) (node (node (lf 85231410240267290920763402) (lf 8265096191712208519192) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 95509714830349899919687724) (lf 16577036300) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8657838175) (lf 8560181039900245147660) (lf 8657838175) (lf 8657838175)) (lf 14167680482238421467232)) (node (node (lf 15101075609) (lf 7895981169550786134046) (lf 15101075609) (lf 15101075609)) (node (lf 1468220762757849094) (lf 16577593424) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1621361843598311464) (lf 9445624756539425865742) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3391797))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221903) (lf 7084387492795500675124) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 78074452492296) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 114362497499206) (lf 1728691) (lf 1728691))) (node (node (lf 1269907) (lf 123158725222496) (lf 1269907) (lf 1269907)) (node (lf 4362543157) (lf 16644636792) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 5682236762817187397644) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768189) (lf 8707854103567829532742) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10537361549) (lf 94568469331996) (lf 10537361549) (lf 10537361549)) (node (lf 9298023808194401632412) (lf 1071933685114978316) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 17248821457) (lf 8707863078881247084556) (lf 17248821457) (lf 17248821457)) (lf 1157564758855778496)) (node (node (lf 15369412777) (lf 900825489865179176) (lf 15369412777) (lf 15369412777)) (node (lf 128107132035209) (lf 1112497971423395888) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 8707908115977032499214) (lf 1925227) (lf 1925227)) (lf 3178821))) (node (node (node (lf 1188972293469052932) (lf 109964250251288) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1369129474381414440) (lf 136351522422836) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16443482325) (lf 103363220307976) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 130856648556636) (lf 16443547861) (lf 16443547861))) (node (node (lf 116560313385106) (lf 1117010368419266646) (lf 116560313385106) (lf 116560313385106)) (node (lf 16711622809) (lf 9372081019704308629600) (lf 16711622809) (lf 16711622809)) (node (lf 9298167940976408625308) (lf 7674539165976971395084) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345000124) (lf 8707863116264642429008) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832607389) (lf 7084387479601361141788) (lf 14832607389) (lf 14832607389)) (node (lf 17114325179) (lf 1112516660839645198) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418583777378) (lf 8781343811501069385742) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3260685)) (node (node (lf 15503515811) (lf 9372080988917983051816) (lf 15503515811) (lf 15503515811)) (node (lf 1679499) (lf 990900775847247923) (lf 1679499) (lf 1679499)) (node (lf 1639378441399517284) (lf 7305703371390492999706) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293515))) (node (node (node (lf 1206988890263601156) (lf 1116978478823964700) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1482805) (lf 1117002671636545600) (lf 1482805) (lf 1482805)) (node (lf 8120885333) (lf 7305757404690416893960) (lf 8120885333) (lf 8120885333)) (node (lf 141303956185273) (lf 8707755012281399296048) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7895918115861830975622) (lf 1135043458626453624) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33539064504349) (lf 1112485874110955528) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862815) (lf 140746884644876) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106334) (lf 9445795936206219739228) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966579343) (lf 8265096193911231774748) (lf 14966579343) (lf 14966579343)) (node (lf 12953559225) (lf 1153006175592538138) (lf 12953559225) (lf 12953559225)) (node (lf 131407277777063) (lf 8560081961807954444302) (lf 131407277777063) (lf 131407277777063)) (lf 3359011)) (node (node (lf 12416589993) (lf 9298023798844391161900) (lf 12416589993) (lf 12416589993)) (node (lf 1062970472298815628) (lf 1062963873282097232) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1135037413527748780) (lf 8191291202118238208026) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3277151)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (node (lf 15906218125) (lf 6862999539014284247086) (lf 15906218125) (lf 15906218125)) (node (lf 16040714383) (lf 5239505895649074839560) (lf 16040714383) (lf 16040714383)) (node (lf 2056437) (lf 127555160834096) (lf 2056437) (lf 2056437))) (node (node (lf 1155209) (lf 109963646165050) (lf 1155209) (lf 1155209)) (node (lf 1515671) (lf 1117010368754810966) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 8781641045777941495816) (lf 14967070931) (lf 14967070931)) (node (lf 16846119099) (lf 8781541995173441486908) (lf 16846119099) (lf 16846119099))) (node (node (lf 6862900449933387776138) (lf 123155503644696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139101174472891) (lf 891811141905858572) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313297) (lf 8117504218126684389388) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002361)) (node (node (lf 1306097771362959395) (lf 13423067166) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 127007486189767) (lf 14898937907) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659625) (lf 8707800029585975410702) (lf 128108608659625) (lf 128108608659625)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731410598) (lf 9297996781644673400884) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916691) (lf 8117206978352254140424) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 129755660517446) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 136352864755832) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 8265105231896812109908) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 7305550241306580729868) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 8707863110767084290118) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12684861595) (lf 900815593455075356) (lf 12684861595) (lf 12684861595)) (node (lf 4362592315) (lf 9529876494) (lf 4362592315) (lf 4362592315)) (node (lf 6778806307) (lf 9445777877827245113356) (lf 6778806307) (lf 6778806307)) (lf 3227907)) (node (node (lf 125356406538402) (lf 9371810772940340330536) (lf 125356406538402) (lf 125356406538402)) (node (lf 127556839325832) (lf 1044931877552939056) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960547) (lf 9445795893325266255886) (lf 7449960547) (lf 7449960547)) (lf 3293509))) (node (node (node (lf 11342651529) (lf 1008889888743620632) (lf 11342651529) (lf 11342651529)) (node (lf 12953460911) (lf 9298023806540972556346) (lf 12953460911) (lf 12953460911)) (node (lf 6376054855) (lf 122054918258696) (lf 6376054855) (lf 6376054855)) (node (lf 1040503) (lf 130856782774366) (lf 1040503) (lf 1040503))) (node (node (lf 5838675991) (lf 1117015862219309152) (lf 5838675991) (lf 5838675991)) (node (lf 138001528610971) (lf 138555109113976) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690001951) (lf 8707556834106585333772) (lf 53332690001951) (lf 53332690001951)) (node (lf 2089087) (lf 8781695128555888640080) (lf 2089087) (lf 2089087))) (node (node (lf 52228882915343) (lf 9297996768450533867548) (lf 52228882915343) (lf 52228882915343)) (node (lf 9371810785588751483038) (lf 1112518859862933518) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 134706081112293) (lf 108861181181966) (lf 134706081112293) (lf 134706081112293)) (lf 3211535)) (node (node (lf 8486285992611741450374) (lf 900818893063749676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695883) (lf 1071965570347876403) (lf 1695883) (lf 1695883)) (node (lf 139104127639781) (lf 8560081968405024210970) (lf 139104127639781) (lf 139104127639781)) (lf 3244369))) (node (node (node (lf 918828892453707914) (lf 954855489308098600) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685090997) (lf 8265105220901695832128) (lf 12685090997) (lf 12685090997)) (node (lf 8120885273) (lf 7674737322161552801800) (lf 8120885273) (lf 8120885273)) (node (lf 1121531563521933496) (lf 8191291214212866113584) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1261038683667218440) (lf 9150287705672744402968) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723570860061) (lf 936847137911209992) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 8191147079233580695564) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 9445777922907221852254) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302685) (lf 123155772080156) (lf 1302685) (lf 1302685)) (node (lf 17248559289) (lf 12013928496) (lf 17248559289) (lf 17248559289)) (node (lf 127008828350631) (lf 8117414147233648443406) (lf 127008828350631) (lf 127008828350631)) (lf 3424553)) (node (node (lf 15637881001) (lf 13423181868) (lf 15637881001) (lf 15637881001)) (node (lf 7449747535) (lf 1071971068510322768) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538449985582) (lf 9445669799132769419290) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3408231) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 9371909854331165917228) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1153042462899437660) (lf 7449862223) (lf 7449862223)) (node (lf 140203773255855) (lf 8560289133987883630618) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 9961593105863866925062) (lf 864785695783780396) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 466967) (lf 125357211287616) (lf 466967) (lf 466967)) (node (lf 1549304248956256280) (lf 8781541966586139164680) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8389615707) (lf 8560280138883256778800) (lf 8389615707) (lf 8389615707))) (node (node (lf 1515673) (lf 9150359763266782461976) (lf 1515673) (lf 1515673)) (node (lf 68723839311917) (lf 999873890375589896) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918370892693662) (lf 8117414146134136815628) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808609) (lf 9445804952201567518828) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1286297) (lf 126454307012636) (lf 1286297) (lf 1286297)) (node (lf 1859779) (lf 16577429564) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266164902) (lf 9445579720543152078862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359023))) (node (node (node (lf 106501) (lf 3359091) (lf 106501) (lf 106501)) (node (lf 61026184060943) (lf 1008916279371497518) (lf 61026184060943) (lf 61026184060943)) (node (lf 22549241934) (lf 7305541231908302716936) (lf 22549241934) (lf 22549241934)) (node (lf 2023651) (lf 114361826410556) (lf 2023651) (lf 2023651))) (node (node (lf 1450121) (lf 1008911878976176192) (lf 1450121) (lf 1450121)) (node (lf 1564839) (lf 1135030264822464608) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 9445732839631948070920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492541) (lf 8191291226307494019142) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1286173) (lf 8264898035527627112476) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 999897532962947084) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321437) (lf 9445669791436188024844) (lf 15101321437) (lf 15101321437)) (lf 141304358772929)) (node (node (lf 12148088995) (lf 9150593953745941037086) (lf 12148088995) (lf 12148088995)) (node (lf 8486466157489772093634) (lf 15839158380) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899561) (lf 8707854072781503954958) (lf 136904835899561) (lf 136904835899561)) (lf 3309885))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 1135017069340753972) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9445372551661757775880) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 127557308317776) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295670931) (lf 1008922877850550356) (lf 14295670931) (lf 14295670931)) (node (lf 12416622745) (lf 9150593984532266614870) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218653) (lf 8707502790911056789516) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224522429) (lf 9445795924111591833670) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1548445) (lf 6862999529118679597084) (lf 1548445) (lf 1548445)) (node (lf 4228243487) (lf 891811142040076302) (lf 4228243487) (lf 4228243487)) (node (lf 8634112179769926238370) (lf 6493947546356924235790) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178761)) (node (node (lf 3154452519) (lf 123156577386536) (lf 3154452519) (lf 3154452519)) (node (lf 647179) (lf 891816092325429308) (lf 647179) (lf 647179)) (node (lf 16040943843) (lf 114359544709146) (lf 16040943843) (lf 16040943843)) (lf 3260743))) (node (node (node (lf 122891) (lf 1116999920173121560) (lf 122891) (lf 122891)) (node (lf 483379) (lf 123157785346106) (lf 483379) (lf 483379)) (node (lf 122609976533143) (lf 7305703361494888349704) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023655) (lf 130857722298476) (lf 2023655) (lf 2023655))) (node (node (lf 10268893319) (lf 15436636262) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078618) (lf 630578722608611336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105784551419033653416149022) (lf 108861046964236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358985951) (lf 8560289170271767347292) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10671579287) (lf 9298023790048298139676) (lf 10671579287) (lf 10671579287)) (node (lf 11806492703664705601592) (lf 792718200235491354) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 129751902421006) (lf 1892455) (lf 1892455)) (lf 3375385)) (node (node (lf 57727649128457) (lf 900822191598682156) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925259) (lf 990906279244038224) (lf 1925259) (lf 1925259)) (node (lf 130307497500845) (lf 8781496940485470027802) (lf 130307497500845) (lf 130307497500845)) (lf 3178845)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 59927477723149) (lf 9371954890327439704108) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966989007) (lf 1062971565098647603) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712696787118) (lf 8781713113267584204826) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7600842271574514024582) (lf 1116987274916986924) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 974911) (lf 9298276011418640646208) (lf 974911) (lf 974911)) (node (lf 6376087579) (lf 8560226073697495678984) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 8707863098672456384560) (lf 16980599019) (lf 16980599019))) (node (node (lf 17044376608787) (lf 1117002668952191000) (lf 17044376608787) (lf 17044376608787)) (node (lf 68723570810909) (lf 1112467182681440268) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051153) (lf 7674737324360576057356) (lf 53332690051153) (lf 53332690051153)) (lf 70926889590849)) (node (node (lf 15101075613) (lf 9298275991627431346204) (lf 15101075613) (lf 15101075613)) (node (lf 178127595274244) (lf 13959299123) (lf 178127595274244) (lf 178127595274244)) (node (lf 57731273498665) (lf 8560181040999756775438) (lf 57731273498665) (lf 57731273498665)) (lf 3309873))) (node (node (node (lf 1543626759) (lf 3539315) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567662002214) (lf 9150593962542034059310) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15101206733) (lf 8707493781512778776584) (lf 15101206733) (lf 15101206733)) (node (lf 2056371) (lf 129754989428796) (lf 2056371) (lf 2056371))) (node (node (lf 936845489046913160) (lf 116561655914580) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 2023591) (lf 1117018065336205412) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 8781713103371979554824) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419772) (lf 9445669823322025230406) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 7084324429206577840156) (lf 51131384569869) (lf 51131384569869)) (node (lf 7084401006900703232156) (lf 1062947927746248716) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345474257) (lf 8781641047976964751372) (lf 141302345474257) (lf 141302345474257)) (lf 1157564759124410592)) (node (node (lf 15369412771) (lf 8264925063722461151272) (lf 15369412771) (lf 15369412771)) (node (lf 128107132035271) (lf 17180917811) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425576) (lf 8707863079980758712334) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440961))) (node (node (node (lf 1188963496369373188) (lf 702645114081869848) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416605737) (lf 123157382692916) (lf 35737416605737) (lf 35737416605737)) (node (lf 958549) (lf 8117261021547782684680) (lf 958549) (lf 958549)) (node (lf 16980549861) (lf 122060555403356) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295670941) (lf 1008923973604081750) (lf 14295670941) (lf 14295670941)) (node (lf 16711688377) (lf 139653010145376) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344028) (lf 6493947545257412608012) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104127525053) (lf 8781641085360360095824) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14832607389) (lf 98966515908636) (lf 14832607389) (lf 14832607389)) (node (lf 17114341567) (lf 999897533097164814) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 8191048001141289992206) (lf 7315726437) (lf 7315726437)) (lf 3178765)) (node (node (lf 11745435815) (lf 126455112319016) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 936857586157355078) (lf 1679555) (lf 1679555)) (node (lf 68726792478821) (lf 129752707727386) (lf 68726792478821) (lf 68726792478821)) (lf 3195211))) (node (node (node (lf 1269899) (lf 1008892087766876188) (lf 1269899) (lf 1269899)) (node (lf 1532083) (lf 1008916280579457088) (lf 1532083) (lf 1532083)) (node (lf 1108007568553853078) (lf 8560081958509419560968) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 8117459201921619902512) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10671546503) (lf 16913031292) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026781) (lf 12013600776) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862875) (lf 127552744914956) (lf 140202833862875) (lf 140202833862875)) (node (lf 140204578824415) (lf 8707908158857985982556) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10671546511) (lf 1117002669220626460) (lf 10671546511) (lf 10671546511)) (node (lf 12953575613) (lf 999883785980239898) (lf 12953575613) (lf 12953575613)) (node (lf 131407277777123) (lf 7674638246268285353998) (lf 131407277777123) (lf 131407277777123)) (lf 3359007)) (node (node (lf 11342766217) (lf 8265006130714777223212) (lf 11342766217) (lf 11342766217)) (node (lf 15906611405) (lf 999913474472263760) (lf 15906611405) (lf 15906611405)) (node (lf 1067481769849749676) (lf 8707755000186771390490) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3342685)))) (node (node (node (node (lf 1335435) (lf 3260781) (lf 1335435) (lf 1335435)) (node (lf 130304812916909) (lf 9298276000423524368428) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893165199) (lf 1062977063395098728) (lf 13893165199) (lf 13893165199)) (node (lf 1007667) (lf 114361021104176) (lf 1007667) (lf 1007667))) (node (node (lf 14026924169) (lf 12080734260) (lf 14026924169) (lf 14026924169)) (node (lf 1515699) (lf 14228717652) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 8191345235418162102280) (lf 14832853203) (lf 14832853203)) (node (lf 17114816731) (lf 8117459208518689669180) (lf 17114816731) (lf 17114816731))) (node (node (lf 85232590831888008332066826) (lf 9150539907251877609496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 95509714816837451367415836) (lf 1112485874379390988) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010329681) (lf 8707754992490189996044) (lf 70925010329681) (lf 70925010329681)) (lf 14167680482238421270592)) (node (node (lf 1843393) (lf 8264916051025648255006) (lf 1843393) (lf 1843393)) (node (lf 1468229558850871302) (lf 14764703795) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1621361843598295080) (lf 8117504219226196017166) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3473717))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 900822192135553076) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107603027) (lf 6493893499862860808200) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 120959567364166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1728659) (lf 123158725681248) (lf 1728659) (lf 1728659)) (node (lf 3825639465) (lf 16913072252) (lf 3825639465) (lf 3825639465)) (node (lf 12839366271999406669852) (lf 78074720927756) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180253) (lf 8781641079862801956934) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12684861595) (lf 9150359765465805717532) (lf 12684861595) (lf 12684861595)) (node (lf 9298010295745849426076) (lf 1112519959240359948) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1153045214564942032) (lf 8781650055176219508748) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1157563659344150720)) (node (node (lf 15369412781) (lf 8265006128515753967656) (lf 15369412781) (lf 15369412781)) (node (lf 127557309112518) (lf 1112503468981616688) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449976939) (lf 8781695092272004923406) (lf 7449976939) (lf 7449976939)) (lf 3195205))) (node (node (node (lf 11342520455) (lf 954846693215076376) (lf 11342520455) (lf 11342520455)) (node (lf 11879702701) (lf 138550545711156) (lf 11879702701) (lf 11879702701)) (node (lf 134155184283858) (lf 108860778528776) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443416757) (lf 140752253354076) (lf 16443416757) (lf 16443416757))) (node (node (lf 116560313417874) (lf 1035951068926492768) (lf 116560313417874) (lf 116560313417874)) (node (lf 9150449853405299277976) (lf 126459138850916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1826911) (lf 8117261023746805940236) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 8781650092559614853200) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730829) (lf 900822190524940316) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819226783) (lf 1062927584633184270) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132963) (lf 9445426598155821203470) (lf 130307766132963) (lf 130307766132963)) (lf 3293453)) (node (node (lf 11745419399) (lf 95669054717996) (lf 11745419399) (lf 11745419399)) (node (lf 1695939) (lf 1112510067527876678) (lf 1695939) (lf 1695939)) (node (lf 1639370194860933164) (lf 7674638252865355120666) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3342667))) (node (node (node (lf 1206988891270258698) (lf 1116999920441557020) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11363716799950966136882) (lf 1135017070146060352) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5839167513) (lf 8117414143935113560072) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284712) (lf 8781541988576371720240) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1253401) (lf 900805697581842456) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 891811141637423112) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 7305703363693911605260) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099734106302) (lf 9445804943405474496604) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966841503) (lf 8265105201110486532124) (lf 14966841503) (lf 14966841503)) (node (lf 12953559217) (lf 1153019921233346586) (lf 12953559217) (lf 12953559217)) (node (lf 128108608413863) (lf 8707655914397899292686) (lf 128108608413863) (lf 128108608413863)) (lf 3391779)) (node (node (lf 11879653513) (lf 9371810775139363586092) (lf 11879653513) (lf 11879653513)) (node (lf 1695823) (lf 1112518864292118608) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8560226083593100328986) (lf 1957999) (lf 1957999)) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 1062952877965025420) (lf 9297969756748374245422) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8781650092566125265038) (lf 5682227753418909384712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007267) (lf 129754184122416) (lf 2007267) (lf 2007267))) (node (node (lf 11879424137) (lf 1008908580441292858) (lf 11879424137) (lf 11879424137)) (node (lf 2023609) (lf 1135024767264325718) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 9445723832432693313544) (lf 16846151899) (lf 16846151899)) (node (lf 9372081034554964132026) (lf 8781641074365243818044) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043492070650799079562) (lf 9150593950447406153752) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100906021045) (lf 1112497969007476748) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838161) (lf 8191291194421656813580) (lf 8657838161) (lf 8657838161)) (lf 141304359002337)) (node (node (lf 1368227) (lf 1144024267119116318) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 15570722920) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 8781587005880947834894) (lf 136904835915977) (lf 136904835915977)) (lf 3473719))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 1071953480082833550) (lf 8265006135112823734324) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698602707) (lf 8190993954647226564616) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 130855172161606) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147957907) (lf 139651399639166) (lf 12147957907) (lf 12147957907)) (node (lf 3825541145) (lf 9150548947436481200212) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 7674485122781442850828) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 8781650087062056714310) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832345243) (lf 8264925057125391384604) (lf 14832345243) (lf 14832345243)) (node (lf 4362592303) (lf 12013649934) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 8781713105571002810380) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 125356406571170) (lf 1026930677478359080) (lf 125356406571170) (lf 125356406571170)) (node (lf 1044949476249747592) (lf 1044931878560006192) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8255299691) (lf 9445804900524521013262) (lf 8255299691) (lf 8255299691)) (lf 3342661))) (node (node (node (lf 13490135177) (lf 1008913529116033048) (lf 13490135177) (lf 13490135177)) (node (lf 106114751766697) (lf 1008916280176803898) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839052823) (lf 127552476479496) (lf 5839052823) (lf 5839052823)) (node (lf 974951) (lf 140752387571806) (lf 974951) (lf 974951))) (node (node (lf 2080563219) (lf 1117015865977405536) (lf 2080563219) (lf 2080563219)) (node (lf 855787295844221082) (lf 139654620758136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 8781343810401557757964) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023726687) (lf 9445777915210640457808) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 52228882882575) (lf 900825489059872796) (lf 52228882882575) (lf 52228882882575)) (node (lf 1581121) (lf 1153019920428040206) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 114358739402766) (lf 15906709733) (lf 15906709733)) (lf 3244303)) (node (node (lf 1384489) (lf 8264952087519248678956) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 1071965570952183878) (lf 1794243) (lf 1794243)) (node (lf 130307900350637) (lf 8707655920994969059354) (lf 130307900350637) (lf 130307900350637)) (lf 3260753))) (node (node (node (lf 1171471) (lf 1008898684836642856) (lf 1171471) (lf 1171471)) (node (lf 1515701) (lf 123158187999296) (lf 1515701) (lf 1515701)) (node (lf 8120967253) (lf 8117459179931387346952) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315186360) (lf 8560226095687728234544) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1253527) (lf 92369177608216) (lf 1253527) (lf 1253527)) (node (lf 35738221977645) (lf 936823497270362120) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161194702) (lf 8560081960708442816524) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2105473) (lf 8781713150650979549278) (lf 2105473) (lf 2105473))) (node (node (lf 12953313437) (lf 9150593952646429409308) (lf 12953313437) (lf 12953313437)) (node (lf 17248559281) (lf 16577331248) (lf 17248559281) (lf 17248559281)) (node (lf 131407143297191) (lf 8191201123528620867598) (lf 131407143297191) (lf 131407143297191)) (lf 3457321)) (node (node (lf 15637749897) (lf 1117002670294368300) (lf 15637749897) (lf 15637749897)) (node (lf 5436465167) (lf 1153035862406725683) (lf 5436465167) (lf 5436465167)) (node (lf 13503584176538181550126) (lf 8191345245313766752282) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3375461))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 90119) (lf 90119)) (node (lf 33538393350157) (lf 123156845821996) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989263) (lf 1153042459476811868) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712696983758) (lf 8707863086577828479002) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9961593105864873598986) (lf 109962706640940) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 516147) (lf 136352327729216) (lf 516147) (lf 516147)) (node (lf 1794139) (lf 9445624753240890982408) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 8707854091473201627184) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393353) (lf 963880281621315608) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311901) (lf 999873892053663752) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 8560136003903971360780) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023808577)) (node (node (lf 12953297049) (lf 136349911810076) (lf 12953297049) (lf 12953297049)) (node (lf 21744091220) (lf 13288128563) (lf 21744091220) (lf 21744091220)) (node (lf 9076870067985174806694) (lf 7674737325460087685134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522863))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 13423198254) (lf 61026049777679) (lf 61026049777679)) (node (lf 184724396580942) (lf 7674476113383164837896) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023635) (lf 120958896275516) (lf 2023635) (lf 2023635))) (node (node (lf 1712265) (lf 12886040640) (lf 1712265) (lf 1712265)) (node (lf 1564823) (lf 1144037464077221984) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 8707908112678497615880) (lf 1810525) (lf 1810525)) (node (lf 70926889361469) (lf 8560226107782356140102) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537051025421) (lf 92369446043676) (lf 33537051025421) (lf 33537051025421)) (node (lf 103915996946589) (lf 1112511163147206668) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345490641) (lf 8191345237617185357836) (lf 141302345490641) (lf 141302345490641)) (lf 141304224751841)) (node (node (lf 15369314467) (lf 9298167906335885885470) (lf 15369314467) (lf 15369314467)) (node (lf 7896134315035445444742) (lf 15838666860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108474212521) (lf 8781641049076476379150) (lf 128108474212521) (lf 128108474212521)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3211649) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189365801) (lf 1144024268595511348) (lf 26941189365801) (lf 26941189365801)) (node (lf 696403) (lf 84671522357256) (lf 696403) (lf 696403)) (node (lf 16712114405) (lf 129756331606096) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147990681) (lf 14228676692) (lf 12147990681) (lf 12147990681)) (node (lf 16711622837) (lf 126458870415456) (lf 16711622837) (lf 16711622837)) (node (lf 139103053717661) (lf 8781289767206029213708) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527069) (lf 8191345275000580702288) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1810589) (lf 7084360458003596869660) (lf 1810589) (lf 1810589)) (node (lf 8523341855) (lf 1112497969141694478) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 6936669404126758780942) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 2751782919) (lf 9298167911833444024360) (lf 2751782919) (lf 2751782919)) (node (lf 876635) (lf 1112497972228702268) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 120956614574106) (lf 16846282987) (lf 16846282987)) (lf 3293511))) (node (node (node (lf 221195) (lf 109961632899100) (lf 221195) (lf 221195)) (node (lf 417827) (lf 9298167921729048674362) (lf 417827) (lf 417827)) (node (lf 1108007568553951430) (lf 7674638242969750470664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023639) (lf 140753327095916) (lf 2023639) (lf 2023639))) (node (node (lf 14429659287) (lf 16644137080) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 1112466082901360648) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664121374) (lf 114358605185036) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358887647) (lf 8707863122861712195676) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10671579279) (lf 954873082634993692) (lf 10671579279) (lf 10671579279)) (node (lf 11806492703664705601584) (lf 846761396367941658) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 61029942616135) (lf 130851414065166) (lf 61029942616135) (lf 61029942616135)) (lf 3408153)) (node (node (lf 10920940896786848227366) (lf 102266124582956) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8634058124478226382986) (lf 990906275217506384) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127393965) (lf 7674737332057157451802) (lf 139104127393965) (lf 139104127393965)) (lf 3195229)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 1351139265865973805) (lf 136350985551916) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 16040730831) (lf 1112518865231642718) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712428351662) (lf 9445795899922336022554) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1171597) (lf 11678081070) (lf 1171597) (lf 1171597)) (node (lf 974887) (lf 9372062987713613070400) (lf 974887) (lf 974887)) (node (lf 6107586587) (lf 8707800026287440527368) (lf 6107586587) (lf 6107586587)) (node (lf 16980599003) (lf 8781650074967428808752) (lf 16980599003) (lf 16980599003))) (node (node (lf 32437673631771) (lf 1144024266716463128) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570745373) (lf 9395658764) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329693) (lf 8117459182130410602508) (lf 70925010329693) (lf 70925010329693)) (lf 70926889394241)) (node (node (lf 1581209) (lf 9372062967922403770396) (lf 1581209) (lf 1581209)) (node (lf 1630279) (lf 13960110160) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 8707754993589701623822) (lf 66527500754985) (lf 66527500754985)) (lf 3326257))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 136351119769646) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206729) (lf 8781280757807751200776) (lf 15101206729) (lf 15101206729)) (node (lf 1859795) (lf 130854501072956) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 117661167083606) (lf 1204243) (lf 1204243)) (node (lf 2023575) (lf 15436677222) (lf 2023575) (lf 2023575)) (node (lf 68725987057693) (lf 9445795890026731372552) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224768237) (lf 8191345269503022563398) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1279072875734867980) (lf 900814493943431196) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 9298023808194401697964) (lf 1112518859728715788) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101305041) (lf 9445723834631716569100) (lf 15101305041) (lf 15101305041)) (lf 1157564759124410560)) (node (node (lf 12148121769) (lf 6862999535715749363752) (lf 12148121769) (lf 12148121769)) (node (lf 114912455614601) (lf 17181892736) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 8781650056275731136526) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3522881))) (node (node (node (lf 1188972292462395396) (lf 774702708119928856) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1369121227842879528) (lf 9150593965840568942644) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 7852499029) (lf 8707556831907562078216) (lf 7852499029) (lf 7852499029)) (node (lf 16980549845) (lf 127558113624156) (lf 16980549845) (lf 16980549845))) (node (node (lf 98966516727954) (lf 1008923977362178134) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416524441) (lf 9298276029010826690656) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811278492) (lf 6936669403027247153164) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345131228) (lf 9445723872015111913552) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12684861581) (lf 9150395794262824747036) (lf 12684861581) (lf 12684861581)) (node (lf 12819325103) (lf 1112511163281424398) (lf 12819325103) (lf 12819325103)) (node (lf 7852597349) (lf 8559982882616152113166) (lf 7852597349) (lf 7852597349)) (lf 3195149)) (node (node (lf 15503532199) (lf 136350717116456) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 936857582130823238) (lf 1794253) (lf 1794253)) (node (lf 59930565189677) (lf 130852219371546) (lf 59930565189677) (lf 59930565189677)) (lf 3244363))) (node (node (node (lf 1155085) (lf 10470121500) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 1026930679088971840) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 8707655911099364409352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 8191246178216592326704) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429708439) (lf 17046790270) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311931) (lf 9127780360) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025195679) (lf 129751768203276) (lf 123710025195679) (lf 123710025195679)) (node (lf 140204578824383) (lf 8781695135152958406748) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14966579351) (lf 1135017067730141212) (lf 14966579351) (lf 14966579351)) (node (lf 12953575601) (lf 1062934181702950938) (lf 12953575601) (lf 12953575601)) (node (lf 128108608643271) (lf 8117360104038119899150) (lf 128108608643271) (lf 128108608643271)) (lf 3440927)) (node (node (lf 15637749927) (lf 105564659515436) (lf 15637749927) (lf 15637749927)) (node (lf 14832738445) (lf 1112511167710609488) (lf 14832738445) (lf 14832738445)) (node (lf 1135037413930401964) (lf 8781541976481743814682) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3162463)))) (node (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 12684992653) (lf 9372062976718496792620) (lf 12684992653) (lf 12684992653)) (node (lf 16040845519) (lf 1112518865902731368) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 120958090969136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1450127) (lf 13087703092) (lf 1450127) (lf 1450127)) (node (lf 1564857) (lf 1144030867007455316) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 8560280116893024223240) (lf 16846135515) (lf 16846135515)) (node (lf 17114816699) (lf 8560181066288524214332) (lf 17114816699) (lf 17114816699))) (node (node (lf 85232590957989897477251082) (lf 8265105198911463276568) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 95509714830349899516968988) (lf 846775145632071692) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510321745) (lf 8781541968785162420236) (lf 6510321745) (lf 6510321745)) (lf 14167680482238152835136)) (node (node (lf 1008911880251736216) (lf 9371720695450234617886) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1468229559387742214) (lf 14765416540) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 136904835916005) (lf 8191291195521168441358) (lf 136904835916005) (lf 136904835916005)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 131404458745999) (lf 8264979113515059462196) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 6936615357632695353352) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 122059079008326) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 1638539) (lf 10403111059) (lf 10403111059)) (node (lf 4362543145) (lf 17047289982) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 6493893502061884063756) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180221) (lf 9445723866517553774662) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832345243) (lf 9297933718055750565916) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808193998979228) (lf 1153019920293822476) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913040483) (lf 9445732841830971326476) (lf 6913040483) (lf 6913040483)) (lf 3162371)) (node (node (lf 98967590600866) (lf 105564391079976) (lf 98967590600866) (lf 98967590600866)) (node (lf 114362699792520) (lf 990888681219186736) (lf 114362699792520) (lf 114362699792520)) (node (lf 7315742819) (lf 9445777878926756741134) (lf 7315742819) (lf 7315742819)) (lf 3227973))) (node (node (node (lf 13490004103) (lf 954870333587488792) (lf 13490004103) (lf 13490004103)) (node (lf 106114751783081) (lf 8265006138411358617658) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 114358336749576) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 127558247841886) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 116560313417880) (lf 15033524320) (lf 116560313417880) (lf 116560313417880)) (node (lf 94905178124558541550665754) (lf 136354743648356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701915) (lf 8191048000041778364428) (lf 69825498701915) (lf 69825498701915)) (node (lf 9335178535360133824700) (lf 9445732879214366670928) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 8264979100320919928860) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 1062947927880466446) (lf 17114325167) (lf 17114325167)) (node (lf 15638241507) (lf 96766553096206) (lf 15638241507) (lf 15638241507)) (lf 3326221)) (node (node (lf 15503581351) (lf 6862999537914772619308) (lf 15503581351) (lf 15503581351)) (node (lf 1794255) (lf 1112511167039520838) (lf 1794255) (lf 1794255)) (node (lf 1639378441399517228) (lf 8117360110635189665818) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3178833))) (node (node (node (lf 9887652997285959254020) (lf 1135014318951071772) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1387172460663054386) (lf 1144024269400817728) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8120967255) (lf 8707709954294892953608) (lf 8120967255) (lf 8120967255)) (node (lf 9445854497302812360888) (lf 9445624775231123537968) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677910025) (lf 8264843990133075312664) (lf 1677910025) (lf 1677910025)) (node (lf 33539064438813) (lf 1112497968739041288) (lf 33539064438813) (lf 33539064438813)) (node (lf 122610245099679) (lf 7674638245168773726220) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099733975230) (lf 8707908159957497610334) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122606218043535) (lf 117658213859356) (lf 122606218043535) (lf 122606218043535)) (node (lf 17248559293) (lf 1153057304628690970) (lf 17248559293) (lf 17248559293)) (node (lf 131407143526599) (lf 8781442890692871716878) (lf 131407143526599) (lf 131407143526599)) (lf 3375401)) (node (node (lf 15637815465) (lf 954873083708735532) (lf 15637815465) (lf 15637815465)) (node (lf 5436465223) (lf 1071971067906097203) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538450182222) (lf 8707800036183045177370) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3342687)))) (node (node (node (node (lf 873787397950750854) (lf 3309935) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 76974940848136) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 130853695766576) (lf 2007251) (lf 2007251))) (node (node (lf 1450125) (lf 12483387450) (lf 1450125) (lf 1450125)) (node (lf 1564851) (lf 1144031966519083094) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 8560289124092278980616) (lf 14967070875) (lf 14967070875)) (node (lf 2072701) (lf 8707863105269526151228) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539944263818) (lf 86871887822876) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100906021037) (lf 936847138179645452) (lf 139100906021037) (lf 139100906021037)) (node (lf 12987084341976450695248) (lf 8560226075896518934540) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 141304359002305)) (node (node (lf 1859747) (lf 8265096195010743402526) (lf 1859747) (lf 1859747)) (node (lf 118210990497927) (lf 15570231400) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915945) (lf 9445669792535699652622) (lf 136904835915945) (lf 136904835915945)) (lf 3522871))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731410574) (lf 105565196386356) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430134419) (lf 8559928836122088685576) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 140750776959046) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295441555) (lf 139651400097918) (lf 14295441555) (lf 14295441555)) (node (lf 8120639529) (lf 123159530176596) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 8117206980551277395980) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719037) (lf 9445732873716808532038) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572230797) (lf 95667980976156) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 16577052686) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 9445795892225754628108) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 125356406571176) (lf 1035937876733116456) (lf 125356406571176) (lf 125356406571176)) (node (lf 127557309112456) (lf 1112516663121346608) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040960235) (lf 96767358402586) (lf 16040960235) (lf 16040960235)) (lf 3162439))) (node (node (node (lf 13490266249) (lf 1035911486507892760) (lf 13490266249) (lf 13490266249)) (node (lf 12953460905) (lf 13423296570) (lf 12953460905) (lf 12953460905)) (node (lf 122609976631495) (lf 129751499767816) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 129757942218856) (lf 974935) (lf 974935))) (node (node (lf 5838725143) (lf 1135030264486920288) (lf 5838725143) (lf 5838725143)) (node (lf 1126004373065261234) (lf 139654889193596) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364451359) (lf 9445426597056309575692) (lf 69825364451359) (lf 69825364451359)) (node (lf 115457138711704186634616894) (lf 8781713142954398154832) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431759) (lf 8265006121918684200988) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738356260913) (lf 1153057303823384590) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443580645) (lf 120955809267726) (lf 16443580645) (lf 16443580645)) (lf 3260687)) (node (node (lf 26940786663433) (lf 98967589650476) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925315) (lf 1153030368271532102) (lf 1925315) (lf 1925315)) (node (lf 139104127639725) (lf 8781442897289941483546) (lf 139104127639725) (lf 139104127639725)) (lf 3293521))) (node (node (node (lf 43432789794823) (lf 11275427880) (lf 43432789794823) (lf 43432789794823)) (node (lf 1548469) (lf 9150593972437638709312) (lf 1548469) (lf 1548469)) (node (lf 6510256153) (lf 8191246156226359771144) (lf 6510256153) (lf 6510256153)) (node (lf 2056315) (lf 8707800048277673082928) (lf 2056315) (lf 2056315))) (node (node (lf 10268893321) (lf 7822194189957278826520) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977629) (lf 1112503466297262088) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265145767599913156766) (lf 8707655913298387664908) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841401) (lf 9445795937305731367006) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1302681) (lf 9298167905236374257692) (lf 1302681) (lf 1302681)) (node (lf 9445602264933595545776) (lf 12616958003) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394310) (lf 8560136005003482988558) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522857)) (node (node (lf 128104984289417) (lf 8265096202707324796972) (lf 128104984289417) (lf 128104984289417)) (node (lf 6375989319) (lf 1153035865829670992) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 8560280126788628873242) (lf 140203773485231) (lf 140203773485231)) (lf 3391845))))) (node (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (node (lf 59927477755949) (lf 9150593961442522431532) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731087) (lf 1153057309057876060) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983726) (lf 8781650062872800903194) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222791) (lf 1008900883859898412) (lf 11745222791) (lf 11745222791)) (node (lf 417815) (lf 138551351017536) (lf 417815) (lf 417815)) (node (lf 6376104027) (lf 8117504215927661133832) (lf 6376104027) (lf 6376104027)) (node (lf 8523833435) (lf 8781641067768174051376) (lf 8523833435) (lf 8523833435))) (node (node (lf 12416393353) (lf 1008916277895102488) (lf 12416393353) (lf 12416393353)) (node (lf 33538661785629) (lf 1112518859460280328) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 8707709956493916209164) (lf 1843297) (lf 1843297)) (lf 70927023611969)) (node (node (lf 1581213) (lf 138548935098396) (lf 1581213) (lf 1581213)) (node (lf 21743960068) (lf 13289021510) (lf 21743960068) (lf 21743960068)) (node (lf 1908841) (lf 8117459183229922230286) (lf 1908841) (lf 1908841)) (lf 3178801))) (node (node (node (lf 1006706695) (lf 3424627) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585039) (lf 1144024268192858158) (lf 61027123585039) (lf 61027123585039)) (node (lf 184724396580942) (lf 8117197971152999383048) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056419) (lf 122058407919676) (lf 2056419) (lf 2056419))) (node (node (lf 14027202697) (lf 13087801408) (lf 14027202697) (lf 14027202697)) (node (lf 2023615) (lf 1035953272043389028) (lf 2023615) (lf 2023615)) (node (lf 51133398294557) (lf 8781695088973470040072) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 8707800060372300988486) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069837) (lf 6641602571436743295004) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100905971885) (lf 1044912086343639052) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321425) (lf 8560280119092047478796) (lf 15101321425) (lf 15101321425)) (lf 141304224751809)) (node (node (lf 12148121763) (lf 9371954882630858309662) (lf 12148121763) (lf 12148121763)) (node (lf 8486430125394151096454) (lf 15972810803) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835670185) (lf 9445723835731228196878) (lf 136904835670185) (lf 136904835670185)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3277185) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 8265096207105371308084) (lf 35737416622125) (lf 35737416622125)) (node (lf 6241820755) (lf 6493947543058389352456) (lf 6241820755) (lf 6241820755)) (node (lf 16712114389) (lf 130855843250256) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295474329) (lf 1117009265149542484) (lf 14295474329) (lf 14295474329)) (node (lf 12953526441) (lf 136354475212896) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344076) (lf 9445372553860781031436) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104664527037) (lf 8560280156475442823248) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12684861581) (lf 900818891990007836) (lf 12684861581) (lf 12684861581)) (node (lf 12953575611) (lf 936826793187762190) (lf 12953575611) (lf 12953575611)) (node (lf 7047258211) (lf 7305604285601620901902) (lf 7047258211) (lf 7047258211)) (lf 3227913)) (node (node (lf 6912548903) (lf 9371954888128416448552) (lf 6912548903) (lf 6912548903)) (node (lf 1486246157188972554) (lf 990895278289027123) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 1126030764565946594) (lf 122056126218266) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3342663))) (node (node (node (lf 1155211) (lf 954848892238331932) (lf 1155211) (lf 1155211)) (node (lf 417811) (lf 136351925076026) (lf 417811) (lf 417811)) (node (lf 1108007568553951382) (lf 8117360100739585015816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 140753461313646) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 16644595832) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026805) (lf 693629112828510216) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424395685918) (lf 120955675049996) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304358887615) (lf 8781650099156684619868) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12819095707) (lf 1008916278163537948) (lf 12819095707) (lf 12819095707)) (node (lf 11806492703664705568816) (lf 936847139119169562) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 108203214782563847118798886) (lf 140747018862606) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162395)) (node (node (lf 10920940896786378440712) (lf 9297996777246626889772) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14832771277) (lf 999913472794427443) (lf 14832771277) (lf 14832771277)) (node (lf 1135037413930598604) (lf 8117459189826991996954) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3244381)))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 1335431) (lf 1335431)) (node (lf 12685025453) (lf 138550008840236) (lf 12685025453) (lf 12685025453)) (node (lf 14966972615) (lf 1153057309192093790) (lf 14966972615) (lf 14966972615)) (node (lf 9372022478413690945710) (lf 103365904662576) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1171593) (lf 13087653934) (lf 1171593) (lf 1171593)) (node (lf 974871) (lf 9372081002112122585152) (lf 974871) (lf 974871)) (node (lf 8255135771) (lf 8781587002582412951560) (lf 8255135771) (lf 8255135771)) (node (lf 16980598971) (lf 8781695110963702595632) (lf 16980598971) (lf 16980598971))) (node (node (lf 50029859676187) (lf 7896161310237346398232) (lf 50029859676187) (lf 50029859676187)) (node (lf 95507501207548606221221916) (lf 12013633548) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510338129) (lf 8191246158425383026700) (lf 6510338129) (lf 6510338129)) (lf 70926620958785)) (node (node (lf 1843353) (lf 9372080982320913285148) (lf 1843353) (lf 1843353)) (node (lf 1468229559387799623) (lf 13959618640) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 66527500738601) (lf 8781541969884674048014) (lf 66527500738601) (lf 66527500738601)) (lf 3375413))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 131404458762415) (lf 138550143057966) (lf 131404458762415) (lf 131404458762415)) (node (lf 1008921229322191048) (lf 9445363544462503018504) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859763) (lf 140750105870396) (lf 1859763) (lf 1859763))) (node (node (lf 1237139) (lf 117661167542358) (lf 1237139) (lf 1237139)) (node (lf 9076653869361316282518) (lf 1117019164847833190) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718556701) (lf 9445804897225986129928) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768221) (lf 8560280150977884684358) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1286299) (lf 8264916049926136627228) (lf 1286299) (lf 1286299)) (node (lf 9298023808194401697948) (lf 1071955127001006092) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 17248821469) (lf 8560289126291302236172) (lf 17248821469) (lf 17248821469)) (lf 1157564759124213952)) (node (node (lf 15369347241) (lf 9297969753449839362088) (lf 15369347241) (lf 15369347241)) (node (lf 128106595147913) (lf 891811144321777712) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020815994978472) (lf 9445732842930482954254) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3547567))) (node (node (node (lf 1188972293469052934) (lf 109961364463640) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1369129474381430828) (lf 9298167918430513791028) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832804051) (lf 96766150443016) (lf 14832804051) (lf 14832804051)) (node (lf 16980549813) (lf 129757136912476) (lf 16980549813) (lf 16980549813))) (node (node (lf 116558702772370) (lf 14362894422) (lf 116558702772370) (lf 116558702772370)) (node (lf 16711622825) (lf 9372063005305799114848) (lf 16711622825) (lf 16711622825)) (node (lf 9298154428528259072156) (lf 7305604284502109274124) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345131196) (lf 8560289163674697580624) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14832345229) (lf 9297969746852769595420) (lf 14832345229) (lf 14832345229)) (node (lf 12819325087) (lf 1044933529370951694) (lf 12819325087) (lf 12819325087)) (node (lf 7852630117) (lf 8707556835206096961550) (lf 7852630117) (lf 7852630117)) (lf 3244301)) (node (node (lf 11745419427) (lf 9298275998224501112872) (lf 11745419427) (lf 11745419427)) (node (lf 1925325) (lf 1112503470458011718) (lf 1925325) (lf 1925325)) (node (lf 68726792478765) (lf 140747824168986) (lf 68726792478765) (lf 68726792478765)) (lf 3260747))) (node (node (node (lf 1206980094170578948) (lf 13087506460) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466515) (lf 13423345728) (lf 1466515) (lf 1466515)) (node (lf 6510272597) (lf 8781442887394336833544) (lf 6510272597) (lf 6510272597)) (node (lf 136905641238713) (lf 8560181059691454447664) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 17047249022) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 16577003528) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 130851279847436) (lf 140202833862871) (lf 140202833862871)) (node (lf 140203773386943) (lf 8781713149551467921500) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819095695) (lf 1144024266984898588) (lf 12819095695) (lf 12819095695)) (node (lf 17248559295) (lf 1062934182441615386) (lf 17248559295) (lf 17248559295)) (node (lf 131407277777095) (lf 8191147080333092323342) (lf 131407277777095) (lf 131407277777095)) (lf 3490079)) (node (node (lf 128104447402121) (lf 9150449846254446313516) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480269) (lf 1112516665268830288) (lf 15906480269) (lf 15906480269)) (node (lf 9298226494919463764140) (lf 8117504225823265783834) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 15906349229) (lf 9372080991117006307372) (lf 15906349229) (lf 15906349229)) (node (lf 14966972559) (lf 1112519965682810988) (lf 14966972559) (lf 14966972559)) (node (lf 2023669) (lf 122057602613296) (lf 2023669) (lf 2023669))) (node (node (lf 1712271) (lf 864793392365174842) (lf 1712271) (lf 1712271)) (node (lf 1515687) (lf 1008923977697722454) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 8707854069482969071624) (lf 14832853147) (lf 14832853147)) (node (lf 16846250171) (lf 8707755018878469062716) (lf 16846250171) (lf 16846250171))) (node (node (lf 85232590957988797898440714) (lf 9150548914451132366872) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115557187765) (lf 891789696731340812) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838173) (lf 9445624755439914237964) (lf 8657838173) (lf 8657838173)) (lf 14167680481138641207360)) (node (node (lf 1335331) (lf 1008916278297755678) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511622) (lf 14764925020) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 128108608659657) (lf 8560226076996030562318) (lf 128108608659657) (lf 128108608659657)) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 855780697969049742) (lf 102266661453876) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698586323) (lf 7674485120582419595272) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 127556637229126) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 1638595) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 1144050658216755320) (lf 4362543129) (lf 4362543129)) (node (lf 12839492372788973043740) (lf 6936615359831718608908) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067049149) (lf 8560289158177139441734) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361549) (lf 7084333436405832597532) (lf 10537361549) (lf 10537361549)) (node (lf 1564735) (lf 1153057303689166860) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 8781695091172493295628) (lf 7181475939) (lf 7181475939)) (lf 3195139)) (node (node (lf 125355869667490) (lf 9150449844055423057960) (lf 125355869667490) (lf 125355869667490)) (node (lf 1044949476249747592) (lf 1112510066051481648) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8255283307) (lf 8781713106670514438158) (lf 8255283307) (lf 8255283307)) (lf 3260741))) (node (node (node (lf 92919001325703) (lf 963877532842246168) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702697) (lf 105565599039546) (lf 11879702697) (lf 11879702697)) (node (lf 5839151175) (lf 120955406614536) (lf 5839151175) (lf 5839151175)) (node (lf 991351) (lf 129757271130206) (lf 991351) (lf 991351))) (node (node (lf 2080579607) (lf 15033983072) (lf 2080579607) (lf 2080579607)) (node (lf 105016045559963) (lf 136354877866086) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 8559982881516640485388) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872510601273245884) (lf 8707908152260916215888) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 34636696870927) (lf 102265050841116) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325151) (lf 1062927585371848718) (lf 17114325151) (lf 17114325151)) (node (lf 15906676963) (lf 103363622961166) (lf 15906676963) (lf 15906676963)) (lf 3162383)) (node (node (lf 15503515783) (lf 7084360466799689891884) (lf 15503515783) (lf 15503515783)) (node (lf 1925327) (lf 1112516664597741638) (lf 1925327) (lf 1925327)) (node (lf 1639378441399468076) (lf 8191147086930162090010) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3211601))) (node (node (node (lf 11611119757) (lf 13087522846) (lf 11611119757) (lf 11611119757)) (node (lf 12685090997) (lf 8265096213702441074752) (lf 12685090997) (lf 12685090997)) (node (lf 6510272537) (lf 8781496930589865377800) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284664) (lf 8117504237917893689392) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3825410057) (lf 85772107743256) (lf 3825410057) (lf 3825410057)) (node (lf 68723570860077) (lf 936823494652878856) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612319) (lf 8117360102938608271372) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881518900173848766) (lf 8781695136252470034526) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122608365592719) (lf 8412724189696705167388) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526449) (lf 11811577904) (lf 12953526449) (lf 12953526449)) (node (lf 131407143526567) (lf 7305757407988951777294) (lf 131407143526567) (lf 131407143526567)) (lf 3408169)) (node (node (lf 12416524425) (lf 963880282963492908) (lf 12416524425) (lf 12416524425)) (node (lf 6376005711) (lf 1071971072536854608) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 8781587012478017601562) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375457)))) (node (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 8265006131814288850990) (lf 26941189316623) (lf 26941189316623)) (node (lf 184724396580942) (lf 6493884492663606050824) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007219) (lf 140749300564016) (lf 2007219) (lf 2007219))) (node (node (lf 1712269) (lf 13087752250) (lf 1712269) (lf 1712269)) (node (lf 1466535) (lf 15034024032) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 8707863076682223829000) (lf 14698569883) (lf 14698569883)) (node (lf 70926889607277) (lf 8781713131959281877052) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 8043618171440365453450) (lf 7084306414808068325404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557138605) (lf 1112503466565697548) (lf 106115557138605) (lf 106115557138605)) (node (lf 123710025212113) (lf 8707800028486463782924) (lf 123710025212113) (lf 123710025212113)) (lf 141304358969569)) (node (node (lf 15235080355) (lf 8265105202209998159902) (lf 15235080355) (lf 15235080355)) (node (lf 127007083520135) (lf 16577790056) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108608430249) (lf 8191345238716696985614) (lf 128108608430249) (lf 128108608430249)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 9298023803242437673012) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 8707502788712033533960) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 120960238452816) (lf 7852564565) (lf 7852564565))) (node (node (lf 12147990675) (lf 963886881576763476) (lf 12147990675) (lf 12147990675)) (node (lf 12953526453) (lf 9150593983432754987092) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 8190993956846249820172) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224653533) (lf 9445777909713082318918) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730843) (lf 9150368772665060474908) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523358271) (lf 846775145766289422) (lf 8523358271) (lf 8523358271)) (node (lf 15772475619) (lf 9445804899425009385484) (lf 15772475619) (lf 15772475619)) (lf 3326211)) (node (node (lf 1368103) (lf 13423149096) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 1112518862144634928) (lf 745551) (lf 745551)) (node (lf 15906726115) (lf 103364428267546) (lf 15906726115) (lf 15906726115)) (lf 3211591))) (node (node (node (lf 900812294652502150) (lf 13087473688) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 864788446912544936) (lf 1135017069743407162) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976631447) (lf 130851011411976) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 130857453863016) (lf 2040055) (lf 2040055))) (node (node (lf 10268893331) (lf 15301959780) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 630578718045208584) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418591) (lf 96766418878476) (lf 69825364418591) (lf 69825364418591)) (node (lf 115457138711701987074490430) (lf 9445795929609149972560) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10551960982613777399830) (lf 105563585773596) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738222010417) (lf 10335182874) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 122055320911886) (lf 16443613413) (lf 16443613413)) (lf 3293455)) (node (node (lf 57727649128487) (lf 9297969755648862617644) (lf 57727649128487) (lf 57727649128487)) (node (lf 1925339) (lf 1153057307581481030) (lf 1925339) (lf 1925339)) (node (lf 139104127590605) (lf 7305757414586021543962) (lf 139104127590605) (lf 139104127590605)) (lf 3342673))) (node (node (node (lf 9961448981879698046982) (lf 13087604776) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2007221) (lf 9298167925027583557696) (lf 2007221) (lf 2007221)) (node (lf 8120868889) (lf 8560181037701221892104) (lf 8120868889) (lf 8120868889)) (node (lf 8523849851) (lf 8781587024572645507120) (lf 8523849851) (lf 8523849851))) (node (node (lf 10268893321) (lf 8264916047727113371672) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311925) (lf 990866690986631176) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 8781442889593360089100) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841377) (lf 9445804944504986124382) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1581215) (lf 9371954881531346681884) (lf 1581215) (lf 1581215)) (node (lf 1630403) (lf 12617932860) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394278) (lf 8707709957593427836942) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375405)) (node (node (lf 128105521160329) (lf 9150539918246993887276) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449731143) (lf 1153035862407045200) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 8781641055673546145818) (lf 140203773452495) (lf 140203773452495)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p38669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13341a790598d1e0b7282bc3830c65415628684b4a0a70b1c1be5051820a0aba6f4cd0f024a37a2827c81b0f41413610382051a25412e3d287549bd737ac1fd8d58a08b04040674deb9bd60fdc0b88e34a0771b8430547e5906a1f9274bc00f04e137ae1fd83f920760fdc1f983c1077e37ac74b8d8f1b1a36246c88d77207a1b942ea8d871026206c3f485290a0212746a381290a2a12d274bd03b208a3a5c0478c7120520234680504587f240ec6f583f707e60f0c1e0808f208a32048208c7b201602346115049807611a2822d03b011a4112823c66508d1411671c902919c5410e2488500a08331f46418c85207b1244372903ca07f124481ec5210a0140ee71082071c7140e629183ed0292124428084c9099a1bac81bc64d0d9d40d6035903381623dea6f5c3c11bd6175440788350fae40c2814c01f204537ae1fd8d8d1d2e0d8404680691d2e090c1f98d13205220d43c4824f04a208740ed808b001a003c0198c81003e01c43a987f30f4609c4091812b024a3ac47bd8dea84e30c54138821b036940c628d8428a053023c814502f8162127408d502d8eaa1e943ef8428a057081c2ea50298e9a203c1e085d51902344c813c01f00e1409621482511ff21f72811c3c12005408633286610a09407e1e18507099640762218fbca0370f341e490198cca198427d501787a20f240bb8355011540561e783c91ebb15bc304466f8cde18ca08ac01f0099036e08a811701b63d740b050138dca1402808c6b10d7a18ca807c2370c1d1e9e3d38362a01b0f3c1e4856f0c09400e8018070a0171a9c105812b051317541448072a0130dbc1bc82aea00f0f2c1e8900584de09b400e500385121752800cff11e253ffe28a8d249e9b007c0f18f4c9ffb14547714ffb8d3a17527fcc7f30f153fde0b884fc9dd33fd47fb850f0a2a3ba27fbcff51d9a142476a4ff58a22146c28b8ec49fe707fc082805e9fe305ac0b782ae9fdf071c78345038fe6205227fc50307aa13fa7f6c3d707be13f27f5c0e908cd1eae33083510f551bd633086f49fd30b3c10048e991d223927f3c04b0eaf1d5c41987429fcb148c2664fe3804e3f86038874d106a1d1402547d38fa60f1a7efc0231fbb10847edc3871fb31ecc3eb4fd780463f560388fd388423f463aa87a50fbd3f3e1a5837c8cef197c33b4f598cbe3d627e6c82d0e8d19ee32f867a9f97110c2634fc9906a203a794c65f1e513f1e1688f2885ab098c16a47a78f4e20fc41e4fc58cbe0b3c33a4fc3891605640894fc1910e01c23d9c8350f653efe78d874a9f7b008c445806e9eb3169c7ac4fbb81da3ee621a84689f6f01c4445c387110f1d543d287ba909b221c445848110993ed63e0882d0eb520ee3f688330fa91eb63d687af10753ece1a982369f6306c41954faf86363dd27d6c2c104013eae0e685809f4b0d247d24fa984aa08ea7d3c5530c653e1e32f82cf1f0d3e960e58255046d168e32f85a30ce93e8e32f8f869f43072c11b4f9f8c521b427cec3550c113e6e46a88e50e1e2292476c8d50e0623b2791c1e505223c8c3ba4f5d85223d743b64f9586a23e52139c26104e53e6633086890de123a6474870b11491dee410877a9f2f0a5c11b4f9580d609ac34a82e29f27192c3684f918d121b3a7c7c64f0da13e3632786890da1201e41088069f17197c3228f89052e19d2411c65f0c920b1433a47418e82208c30a4f898a7616023c8c8390f211eae34a86f48f2b1d043ca82908ef31eac41787788ec70a4479187629f0f190c33a462b8c560aba7c2c6890c653e0e2b882ae9f0303c41574f7f84d6198434a86329207082c7074801900220fc3ba423d8d121bca11dc23b054608f247ec90308f623f27bec19b03b13dee24b811a8daf059c0b1811f04d60b7431082ae8da71b5c30c86d29eeb09ac34782e091031994072843508cd0b6e13582da90f7197c7ba487990f6220423d88789ef30cec1b382911e461e9a48ac65f122926e633181d10a8215fa4dbc9b913661c0c4db4f778d7e1ccc2638f75859e191c33c4f73950a2b643808ada9ee332fc6cf812b1af53dbe058811a9edb19442b04f6b859a08027b4c173055d202e37387308e7b1cf44054f679e863d1c408c8111ecb20b43da4f63858e08047b0c2a306f93d7e165867a9ebb20bc3cc43a786fe0e9a7adc65f1eb30b3c33d491b92360a9437b4f578c3218a4229491b8cc2119c31486f0922f07342c14913859e19e2488c9111226245c237891a9eab0b4433d491585a219e2488c90f122a11c4488490f88ea11ec4874f538a4e140a7a8c1d50a7615fa7a7c6450ce53d360388f4b849a3d263a688350f113d1e2a5802107113d16038873b8e9e1cec3da83889e87152c2e94f418ea23cfe40d87e89e7b10dc3194f3b83a2073c3044f398b7a0f9279bc10101993cd624c86329e671b143194f318b7a17aa797c02f1e5b088c793407180c201c2795c02900993ca632186769e4f018c04147bd90661ef2792c2910f1e3c8e41f87949e4300bc0414f1f8e963c76419875681ff03fc1574f1b90661d9a144c8150fe61d4a141c28305120d8a78cc4150c193c5e33181cd055d3c561a8869505bd3c4e20c808a9e23069400e4f0f8cc218040ea858495af2b5c2c589cc9e1b07342bf4f0b839a167c1cd85809e1303942334f078a6a159a782c1a10039) (ReplayFast.packedGroup 6 0x127466842899a3640a4768427187e640f469190291dbd0126047874707ea2fd406d83fd07860f040248c2519123234138900b190d09c61f9808f07860f0481e8c910d460a22024c0490e8e0fd406d83fd108609c47628d1b1da21a9c81442718e8e012442183f517ea036c034824307e60f0c3d08bf117e63b2468f80730ea61fcc3c587a3049e094410e81db0116003c01e803b04e21a9476f90090ecd1e863a3804910860fd406d806904860fcc1e087a107ea4272421c3f517ea036c03483fd07e60f0c4218d1b17d22fb4768902900e61a7435187531daa1fcc297878b049e094410e81e301163b3c01e803b20121cbc373907690870fd45fa80db00d2090c1f983c3207a210c68f801f00e61d4c80f875490870fd406d806904860fcc1e088430f4317544078813106a206c3c487a1049e094410e81db1d2e022a421c02907ea036c034824307e60f0c3518d23003e01cc3a9874d0fe620d43c587451e8a01345ed824e8093023c3a383f517ea036c03483c3078201244218c25190e402c64648438e8e01a45fa83f501b6023c02483fd07860f04421874700d22fd41fa80db011e01241b0835b0ece39143a383f507e640a469185290dca41f424d8c8f8e5e1b5432187308ecf0fd434e87670d4e0d7c76f476787ea3b341afc5290dca1cba024c36107fa0fd41f98049191240f464840db840e3912024c35d06be0d841ad83fd07ea0f0c06d8d1b1da23b54814801f0a5e01cc176874b0e9a20cc41a87670e8a01246f88135206501261fa83fd17d62f9c014840107860efc02440db80520d741af836108020ff41fa83f307860efc2918491207a3b7c6918bff17f640a400f80730d3a0bb43aa874b0e9a1e9441988350f761d9c3a28387009a110c0ee84cb01b604d46fc4bf580d20ffc1fe83f507860f0476e8d211da605c48058ecb17ea048c092909297eb0f041fa83ff1dba081c69083f307fa3b4c0b8808f191e007c03887530fe620542e985450e9a20d43a2874b10661d9c3c590290786402c765806904862fd47a14bf9886a18ca5fac3fd07fe0fd4769852300522fd45fc840107860efc1ad835f05da0d74851804981b6077402480f3214b05140ca50a39bee04d484950a183c63caa412c8250c29427e09b80b101a542763538e3ea13740bc6f75099801e06da84bc00f0369210e7628d1b20163b423fcc8430edf1fe43b75095a06637e2849d0331bed3e46264864d1f214246011854b1e89423e259908b8fca1f5a83dc80f106a1f5a816c443099d1d1e3a38e209bd7008c816807097b301ac0b4902e8e8f2f6471c4051905a1d1c027c0510002013a6f4c4491f792f666f58bd90d4e38ca5eccbd9013e422c5ec8deb20f6423c3518de90a5636442028ebca11f36342028eb89bd31a748499095092e423c6f48125080a351a847d09307ce423c8485095a1260f9c26684c70246110c848509399721014687509187863ef2847c443028a1342846c0230786133426381230886222c03a4fbb8cca3eea845cdeb210a2f62844c4fb0cca421e0768468a10b1a7428f83e7209312448245081839608e283dc09717b10b7613582dc97b338c45ec8deb07f64204046907aa1070b44157508187ee0fec5ec8deb0d3a0fb40a48fe5011a36227f2c4911fc941fe27d8fb98cca3ee283cc5c50b8618ca5eccdeb07860f045ec90791c66402c71c507d82e2404a83dcd8d0d4e361a83ccd130d4e34325eccdeb17b241e4718869d07860fdc6878eb90d463af4297907b092e37a40a2901d09a141ee34e9048a0f31a742488523209305142664bd9879a2f648248e30a0ef402415786710e6541268268deb0d3a0fdc6878eb90d46008c0388ebd0eaa1e943dd852f070e110c0a284ca97b32f64718504182fe1cba5ecc3f907f60f44826824307e62f646c68d131d8205c4011903d00e23b0c3a9875506c2407e3f987a50f161eec127825107122f6e10e81db0a8a2f6a5ecc3f907f6148c80d83cd1bd61a741f986a317b2363c6c890130dca05e40b684fb1f72132a5eccdeb0d460fe4291901b09a60f341e8904d0d3a0fcc0b8808f09fa410480f801f17b201c409183050ea6132c3f984350f16093c10e90490115407e68b90131a292f661f983f909a637ac351817120820f44826824307860f0403987530fe620543c585d30a8a2f647a1c24f04a208740ed8bdb8116003c80f4bd9878241341e180730ea61fcc40a85d30a8a1d3441a87450e9620cc3b387550f4a1f7c1f98523079a05c46f586a32036134c1e8869d04860d7c176835d17b6022c0078025007a00ec5ec903d20ce2f741578f431d7e07e480fc21b036d2f6600f8bd903ba01325edc3c300e61d2c41987670eaa1e943ef87530fe61e2c0b884d307e6087412681dd17b240f471e4bd987f20fec1e683c3077e2f645ed80db1bda10a409a901ea0eb06e4839c27b055d41c68358ea908063a8a835c3f907ee3aea82fc21b13d937ae6f58e209f23124481e8f910a0137ae6f5906b20bd41be28b84b0a0db0514264506b840e413404f8ea6a0bf417c04f906a9edf019c0b481311edd41ae6f58e30a0d303cc06750138a52404a833c6ef0a01417e6f5905f014a38e4671902918a54196372860aa0c7086c49850618dca40f439785010e621a3432186d4a0bf3a9c685905d8046408a82dc11f0236)) (q (ReplayFast.packedGroup 6 0x20ac30a47cd904e18523e5c8290c290f1e3e783c68f931f341e3479b8f960f1a3ccc7d1078d1e5e3e483c685231e6c14847738f320a423b8c797052106663b881988e6f1dcc0cc40098e6e002239fc73f00111ce639c80088e6b1cd40044f218802018c7904fc78cbe3f1a7d5c6631f553fae21e8fea847b198411e45a3859e168a7c5c5951f153e263318f889ef701ac7bd4f558cbe3d527a7c65f1e9d3d7e32f8f5e9227197c4894f518cc63d4248bc663122d0476035811c823301ac08c411f80d6047a090c06b02410ea61bf83a887470dfc1d14f1380d23c4a045c06901151bc633086f085c709ac17142e184d60b8237cc6610df11bce33086f2823701ac08d44418702110203cc06700f119e632f86788ceb197c33a46738cbe19ca37bc6610ded160633185808b0b198c2c2457d8cc615f2786c6631e1915fe331857e8b07198c2c143a586fe0e922a1c3830a853c2e3328f0a9e13199478444658cca1192236c66508d9119e332846688d71994235505b890a410622184c88fe3206c3f850398af60762819c6690b2540be1578103205309ec066501f8f661d1280ec41107c92fa624a8be88f6b076c2a281b6821f1ed4416875b0f9a020408783c69e8701a47a1500b88b20f1c1c887cb106a1efa7fbc3c907aa132240ec7f310393e4636d85f881b3105c24885231fed020e01780630e8a1d643df804b009a0204041839101b20d0c0e18f489ee300d401b82ae91eb051408088f49ea716cc2fc4f49822a012c15d8f229e2b1054248852309f9200640081e49da711cc0254dfb804637ea74bc04b0e931e943a44dfb80de1d563aa87a50fbe108a6dbc0290229360e0fc82ae98830afc16480cc987710dc2514be9892618ca5edc0231e892f6683883fd07fe3b4a48ed0790c0907fe0ff82ae8f3b0a443d7879c9087005c068483d8cda1cca40ac44f0c651fe632186ce8e8f07ec0de43c3843606f2144c049013e1d1c20082891d2e35fc1fe8d7b009232dc10483c302461fe46bc812717b235123fcc3e70922147c266869d20b90f0e3a3840105123a5c6bf8cb704120ff46bd83ff1b0201241f983c3078201cc3a987f3102a175434e8527107a35e43508d830dca41043fc483d87860f9c248901d098d204e1048ce0900b078c02747f78e8a1d3641a874c8fd30e041f2478d841238aa3b3c01f21410a26024874708020ff474b82891b561d9c04f8123169632fc7b8812507ce14b46a5806b092e02c482d4767840e0ff420087671b3e1a9c3c683c10baa20543f987530786008c03a476787fa10043b3878d813e32fa3b3c52d07ce081c1fe8401169a0f0c052807318761d340149029003e20d434e8745009642345f48fbc8513012404f874708020ffc74b82890fd201241f987f70f1a1b4c40282070ece090c5f9480f84d63c52402ccc30256368a3c6c3f30e8e10040248e9705120ffc3f487f7014a149c372880506b605fc8098f5307be127422a90650c0a08742b1878d198604946a7478d88020f04103824f0f121e3441a87a5101e1f1c2ea83950d4e00a461c47f78246149c1f384910fee3f94264816d0c9a210a3f4c123198a04940958d511b4a01ac0b490328513012404f82888a3b1fa440d87b686bb124426442898e8e10041ff80491d2e31041fe824307e60a24661820506ba36e41b0851d02fe05e44af451d9b7214743fb86d31b461a944c3451d830e417a1aec3f30ff205e4831428980921d1c20083ff1d2e31041fe83f506ba14740b681791026149c1f983e709223f94264864d0d9e188431482888a3b0fd41fe840107fe0d741f9851d0fee204e3698767130d1fde29383e709223e447f2451d840e0f0c1e08187028a1b4c3b385d5102a1fcc3a9807317b6331a1aec2070a4e0fcc1e083bf0df61b943fc817f02f205f44af872f131225e447b835d0d3a196436f85d5107a204c41f881b0fee1fa428e847d096d1fe637286fb0a4e41840c3818d1312247447b8659068a035c36f87f902c13106620809f198931066db820707860f04052900b18823694842902899ab37ec692812919a937ee092812b1bf53d0e0b290329dbf1a4c37a49d1803e078c0388f4904a1273e4e789c50e06274274bc09700912fd67a4824e97e7086c5074bed8dce08d43054be9892611f4239846515812f6e1b08a869087210c36786eb20fd210e372907e900b1b94402865f0e61201637290610e5e1cc432186d50c52126c84384fa8f43189c2e285810c1d0b7e13582de8f17081467647678d461a9c6d344698c6641e41c183e480931d1c1fa80491c450a2623486eb09f501263a3840107ea01246ad4271a07a40e2024c08d0091036e417880480931d1c1fe83f5009205c472040498e8e2fd403483fd07ea023c024812304e2036c612812520663122138c2711d8a04ac68d4271824609c468c8129205e3342138c123024a04ac84d40db84e2048c03480db1a3604948198df081b701a43b383f30a46124481e902120ce036c14447678246347c09290331be9036e06d83f307821a8c2ea9029102e1d9c3d2878c8ecf2c7406d80690486093c128821d03b6022c007803d00760abc10d827b03690a260918d23024a4252138c3f3011e0d841388c2519123244095903d190d09c6182836101b60fcc14482710ece40a40958ec88ecf3464691812920fa) (q (ReplayFast.packedGroup 6 0x47e61ef85eaa3ef04d43f9c49709911dde3f98776a3eb0f7c26451f38a4242ea8f8c14f00f147be8e98420a3db115485d51eba39210828f4c497023d479e24284c8a177105485d51e5a1721d0a8f1c48909650f1e1e38f3f09614786097816920fd43fe2ad90fea3bf197c2d551398be217ac3459138a3bb1ce43a7518ba162121c8c551db8d7e14bc26691d987be179a8ebc74d23ae1f5c21051d780521d2c3a787bd1f9a012c23b8390a3ab42e43ea51cf87f6473c21051d38ec21f7a8e8c7970fa9473e3ea8f1d20c547363ea841ea397243c8e4c7490fbd46e68dc8392a38f1afc26351c58f821f628e1cfd100dd470620b84fca37f243c8decfd100e146ee244879aa1ab05c486a51b98b163caa3c3cf1d0f0d15ce2b982aea36f103c1d351b59e3a467a8d9c00d00bd46c6010909aa35f1ecc1c351ad8b7a182a8d5c7b120d146a63b087d2a34f07dc0f58f05234b02bc15751a3803a02fc0dd51a18e9201328cfc02f080202028cec7c10f9141a601083870096110c834519b8f660e228ccc2230109465e08f915d02353cb62038f2ca32b0aa411c5193899a1324326868b0c65464639f87bb0711463e34a83510de546361a7811ea3173cfc1e3518988de0e428c3c15520fd07fe076846a83df07bc0ff518588061e5a8c1c4410c6546061198235055d45fe227913aa2fb05d48bdc177055d45e621e9046a2ef04ec058811ea2eb0f9408f869705b945ce3a2874d20f945c622f8440a2df02cc8b6c45d088145ae0d5801ca2d300ec01e82aea10f0ffc8434801838e20044155167801e06e28a7c37f229d459602182aea2c70d3c16e516181023c7c037515f87d61b1422884cea2bb0d3c40d515ba23218ca8acc0230a96455e39d806e9ed310447b451558a1a12c28a9c56f0b5945461f7821900f1453e2de901ca29b1afc794511b8c92446a8a5c11f0302451a8a4cf7b023e451e2668167103544f689e8f20a28b10140ac8084a28701ac05880cd034600728a0c0cd0ca6033a89fc52f099915961ff8565071d44f63ac874d00e144ee2e091398b7e18ca89bc393043a158c30447e78f821f9a2c9c73d0b2544d622c8390a26700440675131894241fa799c3eb07ca13342e08f32a25f2fa431985c107c944b6152823ca25701a420c91138b7a156c88951298a8a0e223f7c79b0fdd449e3168466a24b3e243045123880a40ea890c74903b636da88fc5bd1eb943c620290f0a23b06742b68542a2370b1433b51198166110288bc017036d43ce8798db6a22b0e4c7da8f20a22740f488247f7a04e1fdc08a5111840601c2887c6b30c6544360b2808aa217127c31951098a6a071c2b3863f220f200c3f98550a20b0fac2f391038d8a1fa63598be90fd218ca880c165214543fe10881f521fb06dc00b80cea1f70d3440d50f9a1e61d9a87bc7f700dd43d62de82110bd543ce3fb9026a1e3056404050ef8d7218ca876c3eb21d71afc2f350e9887613cc23350e788e60e5237cc7330e621a2437c50e582f2022a871c3510d2a1be27d3c5591f4d438629d857e8f9715443ff87caa1bf1c64368480787920f5c2f54291900e0a4286ec43508cd436e06581bca157101c85550d983c6013486bd01f070d435620b8500a1a7122408b50d1820e03fa867c46301e142c624390b0a19b412c03750cb872243261c387bd0f61431e0cd8240a18b156c2f550c389c61fc43e150c18c9a1b4285fc7bd0e8542f6372900ca15320d437290a8a1771b9427d40eb81ce03ac00e50b99e3a020285bc4850992110c1c350b586b60652859c56f074542c628484b2a15f00e400e50ada03e0e22138c41504e142ae0138f2ca1530f7c302503d833a40f2853c7fd1005428e097907ea143183c27f83978ac611541cb509d8046426e2248386a12b066c00e50938886033a800c12f2001423624e8834a10f15941c95085804e012a83fc0b1023541f600f806ea0e3008c1c3506b88b23d22833c16d055d3d762088f5ca0c7009c04050618412409a82ec0fb02060aba82cc411074940f62aa856b0a8540ee0138f26a027104c01f808aa00302c40674fef80e200047934fc38d2a0d4416e482d84463c82003c159105a001c0404fbd802e03327bbc5b3044617e27b4c56f074d3d2601783909e87009c3a58f1d1e4d3c1e22a83909bd3007c7a44bed87d63dda36bc06b0dad2f660349000923703847b447a18c421e82487c3f50845204e1038812909301846f4484780c23ef241fc41917d920e62e2903a906b10548094833883241f2417c41520cd20b60328fc29057196c7f748298cc2246a413c481121d19ae32d8f068ad3196c2b445678cb6159a32bc6570cd51b7632c86dc8dbf196436f411180ca044208bc065022d20962c48ab082270194089408580c6021213ac26104e901fe031807e8103018c040406f80c201ba039c06100e501d60308074904304bc7a1481b84d641623e6cbd907ea41aa3d7c41520791e163d787848efb1ebc3be47a5905e1f323b9c82f0ee51cfe3d2873e8ec31e943b0479b906a1e6a004c83500111ffe41087fe8ffb20e4412473790721cda3f9c8390ff91da641c8768833320fc0cc4783907e1e0a3b5c83f0ed51fb63f988488f471fcc3d147e19036211a39cc82d0e711f4641687e08f8320b43e0479790661e5a39ac8330e691f3e41987ec8c2b) (ReplayFast.packedGroup 6 0x8240384a7782464102536c209204514761c3851d0961293607684669493156c2f44a47896a1fae86687ea933f049c424499d836e06ec0e68fac932f1b042f44961892214848e3495d808245923f9c13d0fe52556003874a929305f427e44278a36109a3bdc25d20a50e7636486c50c9e4a841ce861d0c9a4ac40a280d501e604044aa8e2b01f6040c0be818d00461aec28d877b0922478426483c909fa1404955896112920fec8f5842114da470a4a4c51b1a9e04944ae894905f637aa4b0c3c90c32187c30b803f148d2556326864f028a03540be861d0c861b2436292a12562255471183e7012e13246bf8491092e3c2474e8de10a2205644ce49558c9a193c0a280d501f604040be818d01e6190c36486c525424ac41ce89610ef612448f084c907920f9c2808df5101e04944aa895d05ce25224b0c1450a22258464f89971919258601189610152025453c8d99092247840138df50096049487b49618a220514011899f14f239f424891e106c208146fa8fb7024a11ec4b0499f87ce025c26484911b563a2c01382051fc10e76362814525624a84326899f073a146c2888d1f1a62265e1f3835c873b1b140a2864d0c9e4ac406a8101133e30ac01086c91a0e05f40c680f301f6040c35d86190c3e187430b877b092247842648cd907920f9c27e85011a3e4aac4078997073a47ac6618a47a02e022c3798233055d1dee327864d0c861874233877b14ee0bf45268a4708e229224cfc64d0c9e03540be818d01f6040495892a10d8a1b24321861d155e027c84f808d013a12442338a79133e267464f8c4d02b230fa53cc51b0a223b424cfc0f30c9a190c4ce899f256e35fc6b9836114ef29f453b847114f14ade010802702b2012c7688fcd0fb210a24cfcdf51a9e10a401387d91f9a4a024cec99d134611c44cf4a07908606ea4feca0708fe27f24b8c07704351dee32686430c3a25ec4b88f0908e225ca13ac77b04e94ad616e811ea5671d3488852b18c9e193426192af831e035280ec37f20394ab601383fb20c61d5c94050b3882242ca955c0e5208d47ae01383fb23d6012a954c027003e3f82953c393238a108a8b1c11f22c6046a952c0d12547005c0dc52a18d761b14732529f88023d2294ec3fb08414a6e24b90a2a5330564831529783b6013a94ac15101a91b3625e864d0d994a4e27883570ded46de82391b708cd4a4605e801ca51f119c48849d586020c1c17a8a30924f2754946892705ce24aa946c9d505d60bc44eb528b84224842944c02723ca0132943c20b1c514a16664820b1b954a0e287842093c315bc3048237007e119c1d449d59252275417e89e0a4f308144818e1a98eb09ac134927894db31d40928c4c907b1aec41e49e782960cc24d8c9b113e2277c17389e6936326c44f082f313ad26c617682ff13a9038e5388a6d0b1e26c206fc0e301be0072940c021009549fe0118070a4fb0fec7934fe787f6009c7f38f26a4f7052c36184caa4f3052c1ba86c3065d49de3ea8422800f3c6c78e8405000d49d62a58388a4e7154c5f451578046455a938c02f242549be074801ca4db15ac3044a998aea0ea203fc02700fd24164828a99120e11d44854a9988f211dc5504905952e24142408a989ef309240e18f78a4d70fec0424a5f86160bc452f5269840a3eda933c50f24cb0fdc213526387f6108a930cfd90845497e1ef83cd0bcd49762c689829f6f008c7db525b87be0f5492cc6630cc2181292bc0270099495602083a6a4a7009c9095251815e033286cc02121b12b0e6b890911969296e1ed83e105420114802499792ce265c0868a5a957f166c33c4abb94ba25a40868998922324444138ab9957211dc2398abe95732aec23e8ac2904f11fc41384791571469606a80cf04d24692927cf7100bd49364df8aa90b1e2ac2925c74b00e14926206842ea48f16cc1fc8796a17342e43a544e782aa115427351d1a3a21092922c2090ba9490e0aa84fca4831d34910523f889212c291ec48707ee1e6a7e8cfd1243d48ee3a7874d1eca1f5c1c384210886141c2655239805e0e4a268d22b204d132e26583cd09a148de28a8420a46b1b6c2725233826a3dea918c49d02d213f2917c51d096d48b61c3851d096548ae00f80272076020408a804b0686035c12281c31bd148a613c80cca44f143c7ef52258ea61d7c03880010101173e2e78796a44700a41c84fdd8a2a11247ee5221824e487e011806ea43b422c212521b8dee1bc414a86190ced17c62d389128bd317a41e785f08ef307542bf41cf803a40140e782ae86cf1de41b3468b8d161a341f25219801e06ea90bc3af00723da2557c3ed02921322555c7310e5e190c4894aa785fe09ca4e0c701067e0d8a4dec33d06c526ee55389c1137a16244dd4aa79556163c2c68aa695572abc2c58aaaa42b0fdc20f883b09c13d9e7a38f671eca0f043ec8422a4270fec21191d31e4d48462de85eca41f1a2437a520d87d210ba82ac48720a946a60318159091646a404048018e9e1d347b288010711482e248841507c948261fc84229e331b9478c5207805248168439203a38a243a900c519083d47fe2209138a3fb132426884850d3a47ee3cb880d0ba93fb61eb8fed09f60d5c379480180521d143df804b009a0e4c15d88008ef71dec3c9518da31a41fa3bbc1e50eee15428e0c4912381)))) (q (q (ReplayFast.packedGroup 6 0x2bfa816c3df26aa47725c2c5e90d962e4a053c07d042e029c2a280a50046434c5c540a780fa4d8c36583eb0bde029c01185bd174e46ac0178b850b7e0f7c03e93630d960fac9b5902d259226e478692ba814f01f4011821326c61b2c9ba85bd174e17a42a280a726e140b65c592090fae1d343d9921f20e2048c816537580fa4dce36583eb042617b29b8d35b17154db613e81bca6d701f410b855b26bf01f49b192f18d9617a28d5d1ab16ed4776011826704ca1cd48ee87b1024640b41c55191804e4642869c3fb0e7340d421143ad87d64bc203ecb7d0046018c133826521a60814038874b0e6a4d548698b7d0046081403883ad0e722e141f5807d16be01ac24b914f174e1d343eb920926bd434e9b58b7697a30d8418843ada6d62df403e87b50046018c133826516d22ed410280710e961d3439a87d7004a00bc0138bd115fe434c1d6926317c1434e1bf90d2a6d7028c9b5936ca6df0dfc1f2536da6c60fac03e802300c6099c1328ae916be2e14013806b092e1cd48a7874b0f621f545d38a77241214b45c5536b8e724d8a9b4c49720394d7e0528b8aa06b3f641c4473980fa008c031826704ca00bc200873923ba1d6c091808102aa40d45af5357840601c49ab874a83fb0fac0fe855b037a43d40db819b033a17a435f9369001e4d7a9b4c3af0b0a4d9e88d85aaa6bf4d7c02f407d80fa04945be51c787f6146c7ef407d80c6099c13191dd243e009c3a5874f0e9a3c6c0038f650fae044408b807d090a2e643da8b9307d6148c57480a5171641c42138443238e2eaa9b2c2030a8a17ba9b1c7b517254d8624b813509994d7e7e385aea6bb187433b533f8d964cfa9adc38926b33f6490453578e6a4d560138ae8a357018c1338265235520ee41d84e4a59f1ce43ad51ab8e721d6c796514388864d4a573c0e508c24b3a3dac84902463efc9aa802300c6099c13280a523562b9c01391430e6a005c3a587430f6201c4026838904061ed28d5c0b10246008c574914380c6099c13280270e6a1d0c8d550d3820204bc8a1805e9f7f049c9108fbf21a54d56011934b17154d4e0809000a1a7099c13190d2a3bb099c132802323ba487a7cecf9d0c094d4629d85991e194d3e29184c8a69b008c9a5c3fb1fb94d2613e9095268f41740664a77a0e229dc90f534587f6018c1338265004e0084211873f0fbd4d0e0149280a6830fd4626533f892e04fc2674fb582660b5c0b381189e5f00bc2008fb51e5d4cf61688676a6770fec91b533980463f7299bc40f07c94cd67698390a6671124858533181760072997c4b907c94cb607990fca657110c7db5329a23616ba993c2092121415e1c09056a343078c8d08f46a64b00847ee4137826e02c48345323843217ba990c3bf08414c7e3238672a63b182430383570b8a13c437a51e1893a478298dc02913814c6625983f724391fce1f687f2a62f055494d5315880a02028d0d1a10f75461621a84648c1b121c8c246078c1a0f5c30351358162046284ac37f008642524e0c3fd2269180e37b87ab06960cc22fec5fd0c060f92355c67f0d56270232bc2bd0cad4c4e13e81baa6230d3412f47ad8c8e17c2342c2b90c6a0bb434283630d571eb4355530f8e4e0b2c794530d82964c02985c1f3036d4c263218672a60f0d5437b5305869a0b8a450c34d0c15225e009911b1eb606e218ec06b063a3dd2448c89711220bfc45052cd880e4b32981c5230329499624492651f7e01ca980c6c3099923b647688e4a2e7007c013917300994be62a291569ed30eac7b446498c924c02089d2f902251dce015802d0ee50d9e15a836703c94c061628678a5ff10047a4504f80ea0c4c8278750a5fb0f8c1e892fb842217b297cc3bf01014bde38e8500a5eb0f841e892f38a5a1322978c6cb0bd91f267b287c8a5df0dfc1c092aaa5db1c647944fcf85961c847e752eb83aa08fa974c6e902e614027dacfb5210d1fd63b087f4a5cf0d843528712a5cb093415a824ea5c7040402f415382a64b4a970c0710e9a1f5c90452df8d9218ca96bc49108164b5a4e8c36113a14b7601f801ca5b71b0c95c52d9899a13241f286c90d6e113c82b52d78a3e140294cc40525311e1e3c3824ca5ab18cc83c838324154b4e10a8078a58300a4960890ea48700fc3ee9243103a0f142fa52cda59a3c9a845c02f210d12d684584b4a5a30f7400e51e5a3ca012a7bdc0b12146127c7bd92cfa282114c0674a718e0e29c2966c75f103a17e2965c00f13720e9a964c409075a4b1e01c83a6a58b14ec2be52c387f6009c21192c1a392013295fc42323920452795c0291e5642fc84352bd816a058c08d52bb84fa06d295cc14306ea0cd295bc1eb033606d2958c0af01fa0342932c127022549862af85570c65490e20987dd0faa20743e784e509c2055422a808b075208742b185faa3f3060404551c38a1649928dcc3cd23f145961de8409077144de0e38568a1ef09f40dc801704da066c81746df868a1b7a2b4c5350ad1433601087d70faa1f643d987bd1f9a46e41c4505387f21092820c18922a1341e2008d06a04716cc2dd87ca908316f41f5920b1dbe0f9236ec8410db9405e93092749fc3156c7d6c3ef04323cc27a4c02f1e3a1ef489b8f269da300841c34d1f8a6a152c2db90a70cd5341e3de8f1d005e3d24040845524853136014839294f3) (q (ReplayFast.packedGroup 6 0xe224851524ce1f5c3d993c7070e000c91e53ff82ca48ca9fec7b5075141ee83d85d68ffb0d241be4393877e123c3fe8392a7f71ef498d53f98d3a132a9fbc4351e1203329fac65108a54fce3de87971a3e0e4a9f8c5b307fe1e5a9bfc27d029a035406980f3002e013c0ed937ea7df081c35391faa7af0d2c37b53b58096013407981db254945ee8bd827b276a0f0a09ec3ed027a125c03c93d7099d4efe2d993bea5ab1abc35d92d4a7db0fd470853eb8d2e0b829f4c3a5075215bc1de53e78af60ea2884c02907ea00843eb87d50fb20c443d987bd1f9a3b441c48c4d221201329f2c4490a2a3f629f1c90f27c31f5c3d98ed10fb23f343ea87bd07ea488c2399342a7bf1f5c9eec7b323614f6e01093d987ea3f723cec47f0b2118563ce84330c294efe81e93bf27af080c7fd53d5833a150a731d2091cc54f4e22192a4a7a346c472753c9a79214029d6c06527594f3e2b783a8a79b081c35393cb8b6617529e4c6d9043a17e29e3c3c50f661f949e2c3850b9612c29e1c6eb0d354f069de81b8a77f0fb40a784cea77b005c06953bb8a8a0e129dcc0d3220f005c0dd482b8a6a441c2b3480384f64a923fec7fd100620aa9dbc7b31da14ed60a8827d070e0e242218545252a034c16692a2a76716cc72353b18db2183a814c10520514ebe3da80d2a2f74604789937922f54eb62449246a32b0a948ca53ab8f724ea628185d6a74f02d400e53a584d209b40dc53a387ea0fdc73653a184de09a4068539f87f20fd4760539d81fa02bc067539b871e0e44000803107120e1c335863f088a429a9ccd29b19b14e5e0fb81eb055d4e5694d8ccaa72715248534b85970a0e124d5c24b048e26aa9c8c1b9036e09f410d538f81fa02bc0784ff388860e122b9c3af1fe615cc1d3538d802e06d29c5cce919de33242459246a52b09f494a538982ee4e1e11a90129bff104c6ff53858f6a00728fdc5b323f54e0e11a81771e254e0692387d4a6ff085495d4d8383da360a9bec0b502414dee24b84cea6f315c47be5369816204e406652f1892e0472187c065061d4a5e8c983e4a4cb0fb49b45177892e45da8dec1f104f606f27a0cf4100e944be0de8269028a06dc0cd819d20ba18cc22791a4a21709f40a190cd86e60cd2827c3cd07be17b26ffc6630cca00fc1d44de382ca0472641cc83024a04ac6ff4c839bc6049c74d4c7d886a114a5c9c3f9084d222e445807497170fe41fb8ee696fb0fe41fa8c8296ef142c28c8ca296d70fd41fb8c7c96bf084c9784b39804620de8de84228d53198c1d4461387d644ba308c3eb0bce0f7c26340a78792029a189c3ff24450c461fa802921990c3e2458796850f09f450381bd050b03cc94b426383e24d8a0b0c489090e37c208bc26904d60cca073c26f04d6047a070c0e701c20332088c1bd0376076c00b80cd01a603cc221804f203e3b4203ec07d1672025c8858b7717162d8c101802300e21d4c3d18b9302222df4410831082232d8c101802300e2099c3a58f1b0ea61e8c5c984a500fa0a1c30982850c22098c13085c916d62df4189830f06c21aa441b876b10422d7c08b8111091605825b5c02316c6080c0388b9307d6048c7f28b7d024a20848278b6a96ef02545bb510b97261b2c5b183eb0406008c038814b1fca2e2c5cc904f87ee48ea5c9cb9316c6080c7dfc4491f6d2d8e03e8b39012e2d8a5b4c0b102722da25b8c0b116d309f40694b6396d22dc45b14b6996d22e2a5dac4a122152da65b1854500462da41f586cb02963f9439c83f717312da65b1854500460e247b287d916d22d7c7df8b9296d347845b48b9296e31514932802307121eec8258bb48623081413182610d3a1afc1898311024a0d845b84bb5976a01c27ecc38717a33f642144bc787ee3f725c2c44301a92da68e18b9896cb1f5c8e14b63a4ca46e42f4869d170a2f1c5b48fbf16c62f448808b6497a3098c130802317a12d8e8808b6297a30814095904e978f17a434e926504c6098401186bf176a01c43a987a316ee2df45e88baa976b2ddc1028b7c96d3098c1308023178e2ed410280710ea61e8c189812522022da25c2d1b9170a3efc8808b5ea6ef059c84a902ea6eb0fe499c5265812a49927d7c68f0c9e3ebc94d86d0a6e33f4c037536b877a0e9a9b1c27703794d7e196935782660b8a9aac66501da0aba974c6c1241d477e33191dea5930fac365814b1fc93e462018f90a51b008c81a890ea4f30e247ec91c2a4cb01f459c4ae781d22b9a355c7010d553dee0978f7a9ef30ad47bc51a9880a46a2301cf990c053fbe1fd8feea473049c93246858e161a124eac9d52519476e1f591daa4030fe490050a9882a42a20fec21103f9225e7a78896a3e314a4974506b880241aa8eec2e524f1240e1048902904f03cc4134a5b853e296a867c041219d431610890c4833309940cc473784ca1cda8d5c401247144de2c591369533104454c4abf8c8e2afa8c8c52f24f542360b4908c9057162c41550d3882e05dc1aa808aa07b0fb48f8415387da054a816c0e51f713fae2e1903c8f6b19947f545a38c8a168a053c3d70bd901f6011806304ce09940539357014e01f401187b526c60fac3658ae9004e46ac9088ba68f6b029c03e87b50046018c9af85452322434c365902d26e9434e031826704ca434a8c8c06304ce09941f590d3a322) (ReplayFast.packedGroup 6 0x146c047824d284e392a126c41902e21e24355803f0ade4e2480993e9215208741198463049a076ca138c0320ba200c15746ab8512408c75a86e506ea1cba2c8c27d25b5071620c85f300464f940478591038a081462e8e4f1cae38ac88483f70a1e052c71c8fdf007e110c13e93af27d1071601193e50be6161c03888371f6e46fc6f5874f07ee110c2258eb90a3611f47e68f651dca3bf464f856f2502013c1c48821028a46440e28e051d3a20ac09289828b23008c9f2841902e250ac809803f1bfe4e2411993e91746501472740f78b220b7c01180f7041229e484888371f6e1d341fc8a6d08861f5c34e842927ca141ca138eec81ef164416f80230dbe080c10287a728261f5c3ec874d0f663f34037838920e2048c2a284430896023c1de8c5d01ee092ca0a818d14dd03de4df804f01ee11f423f8a9f1562064c7ad871f0e4a29bc55a86ab15651e9e72e82df0b22023c62e83bd02e2105c36f820303c61e9c01f901325960e9c7a8899c8f4f26fc01192c1011e4e7c7608917257e4d6c5568025104a4f1c0e58fe88dbf008c03888371f6e37ac3a783f908fa3f34780808f100a32aa2c8c2df00461644104909127ca20dc7db8deb07ee29b422185070d3a1b7ca138ee28dbf0b7c2c882092122008c9f28837237e3edc2218deb0a361e9c01f83f7083217cc0478171077a404c1d3821d0c02266436f8ab48f4f0a2475791911d7d164616f87a7083245ec01f808f077a0e9c2b18591040608147158c5d1cae506c9334591804601c441b8fb71bd61d4c1fb847b0e7a3bd464f81e30b2145ee2f9808f22f51e9e16f808f077a05c4047841900464f94a15803f20260e9c3008e4f0a46410a36fc345004601b40388deb13f21d4c28d821b1ff21b7c17292e50f4e093aa15c5f322f731748848e3882ef0fdc2878fd682eb008c1c4854500da1ebc0ba81771b064e44007917aa8533904a058dc2a5e304d49784319868e0c6440d5427828a132aa12c54f00521ef41e083c5244610c49f947fb87fa0c3a0ccc53903321fec2a84f2b83c63caaa11d04b14f150861c1819d003926062c789809e973d2c53c538b87f24e2aa0fc023202d4426884890ea83b0fd440050238296132a2dcc5b92045398e3eb8e62a837008c3eb87d90f663f3483894198712110c2a2828689d31b642745417857e0abaa0ac1db21f9504e904842307ee3beaa08c1fb0b5d4ace011928d121e15143eb92b3036d0b7e04682dea81b1124a06540f8892122409486a7281b48bc8d8540b88060c3aa04c0b308a5501e2918491105d50162b78feb0a461244231845d0a021baca01c6330aba19ba16fc2df19c94ffe6c181b8a7f3050406653c7882e05c404553ad8c0216aa9c5c5b30bed4a4621a80cea39b4f7c8e1502b84f6035216fc08d05bd34a60018c58965f411c2824b2d8a2a4eb4595c3f923992aee93391c513811e26332866109fd17f610386a70bad138e34e844309950b7e66f923d00420b7c9f28ce685bf48f427183f307f20fd41fb8b2b078201a4596837f007e37fc2fe8d33165e05c406c85230922117423190130a020874869902b0f121f5c8188d3f0dc60b7c3dc8503028a2aec2288633033a4a440ca835b06ea093c1038d089577464469484ca85bf2cbc6ff80211da23d1c1c484431a6e151441081452322360c66d84cb05be2aea815cb2f00423f243d98ed11e8e0e242218d370a8a05146c184cb21ee34a634e902b1a1117f627183f70bfa3d943ec903119d205c43d78cf08bfb48f402384e307e60fdc1fc83f5165a00fc9f48dff004201a47688389088615142fe4b2d808e2cb468a4b2b804234ec6898d3102e24e248098b2b27ca34a2595c1710042148c3d78d3d0a3640c47ec87dd08861fb40a293f91655138e271923d1ea70084666cfdd19cd138e676923d1ea6138ca01803f08461f543ee881d09a6104c666821d19de16cc18785f70ac60ea43da93ff1991333620984230fae1ecc76884431f921f548fc808b21ca132c9e3817d0d3a4e2c2d9830f0baa4a541038ccca80748f46768f5309c6108c3ea94031a2a16cc1878821199d500e9e4923c89c7108ca02841909a6108c3eb87b31da2110c7e487d5008e4f246718dff27d21ed428784e3046a08cc0a28b0f20ba033a271c4d30f6a11546ff84190f9e01a478991f921ca05540b7816b0996138c233869d078a18c42ea934910254f269f084229ea733b491e802108461f5c3d983890a8a3b4422187dd103a405c9f0940528064f246748dff082605c406c85230922118c8098501043a0d5436c8f53165e34dc41081451b06336c87b84cb101e08f455dcabb0e320e6c2d553c99a1e345420b81710a4612442d993c9011550163eb87b31da2110c3ec8fcd001a009494080f3028a033aa01c419247a108c9f080210fae1ecc1c485451da2110c0238069165a37fc9f485fd8bfa2c8c3da8145216b033c84a8bd98206417411a8bd88bfb011c20c93e91bfe0dfc03481710a4612449c4845d08c6404c28085fd04661bac30083a7077a3fac803866f855e360c33785aa965b0ed468781710a461ebc68b851b153d2cae0a28171082e148c24885010db22cac59687af046634f482e851b216a1c4aa00c14304fa03529c5c7d70f663b4422193c709a61f5466d806527154f1e0b281351fee022a91ec08f1839))) (q (ReplayFast.packedGroup 6 0x514a138be909923fdc38c824ca047008c1fd807102ee1d2c78e808502aa1ebc62c4ffb9e3603d401180a30152315c9a58c549ef30a5c1204e9d80463a7278dc0f5014630c274ec4490256222a4f3c3f70a163f5a07ac0f501520dec0fa89e71e363a74101820b1cc6097c5c68b911ef2388a74ec0271d393c6e4f381f506f63c6c101820b04be2cf459d8d571ef308b4117905d2576050c13e8fbc9e3703d4762c02300e21d3c7b28be09d3f11246bc49e783ea02a41bd89e71d3e080c1058e631c46097c10e8ec52076101c7234ec580461d643ad87b31f9a50641c34e9f93ce009c07a80a91d3b008c8138fb70e9e1d347e687d700962fac73ac4491c7d279e07a80a913ce356a511c55d0c9e06f24f3cd650046018490485b307f21f5c3ea87970e9a1ecc83e8387094e357207ac0f50152288c4f34e638406008c929821d04be38160ed92c29447082c101837b03ea097c10e92531c461b0c88549e781ea082c1018a230a5e0dec41e8feb03ea355c59e8b3b04be052c36189e717d208b4117872f0d2a0b8c95e9076944703d410580a90046356c6b292090fae1ecc1c384432322355a48dc22f02271b9c30340f5804601c40548fb71236044c01180710e9e3f34013804b009a2f6c2a28fb7088631e41bd852f0e96076c8ef84430e9a1f5c3de883d008e1bec1da85af0b5a19c42b18c0323562fac5e48bcd08fa03d45358f79144501fe0aa821d00fd044e22191910a5e02a41bd81129bd305540ca4d9581ae0d0c1128de88227008c3a78fcd004e012c079874d0fae1d2c0898beb88fa4a72089c02708863c6c78e8e2317d605148008195019e37dc0aa80ad024a044a5f5c027080e02040aa90a49693008ca0e491b97d63edc2218bdb0a8a008c038874b0f7a14bc1bd883d0152011c2c382431fd607d48ef8c79076a16bc2d686710ac615c45a4934116862fa40bb8d89028a1ebc20a91f1123646925a4c5f30e961ef45a48d851b2a2fa401491ed072936560118d851b2a0ff44004c7983ea477c297837b107a10442b785ab0ce2300c80a86090c0e0f7c38c8982980714bc129822f225e1abca134beb8152008c038874d0fae356c9048d6497cf4fec3d84be58e9a1ecc53b4be1a36235725ecc03f07492ebe2248c9a9307008c26384cd0886048c44545f58cb2196c2fa413f892e04fc26645b784fa4da216fc02926690a261f3852b085d0a1e09d937a82eb37fc5e940f781ee05d470d41c5a522119a0bac1c505be260c02380f700d205d4101828906fe00fc2098dff200a0a1c70e93e9120609f40a181110a8a455c2db87b5212a2f6406645b7828637fc01f817123c24f1c2318dbd046646040938bd906e24c0c70a4289a7da2f842114175838a0b7c4c1804701ee3d9c7db8bdb02ee110c2a28175007e104c5d793e91c2e0dfc034803f200a37fc1448e1882eb0b7c0e28983004601c43a78f651f9a3edc22492e102ee3d9c07b85b70a3611f49a181751cd90a1e101802324121f5c3ec87b31f9a0e24838854508860a1c4814be1a7c238425d7c2df038a008c97080f71c392676011838920e215149e9498381ee023c62745b785be37ac0e24393a7463f5a0bac0f705be2ec45d78e6f1cd639cc0ba8e74838b384c07bc0f7038a3912144c03f2712118c9e391811b0609ec08192a4838b26744c1841905be082404780f700d23edc2218449038a0dfc01f8dff27d240143da909517b2033c0a28e3e838b0b7c10485b7204e1d2c3de8fb70892267407b81c51d424c6c76241c581ee38c441082df041216dc813874f1f9a1d2c3de80f713062f6c2a485451f6e11142258443133a17cc0368061263636dc0148be717d637c40ed81dd0726071414493f28b6f26744c1808f01ee16dc16f47fb828643da2dbcc8915ee2bf457c8afb083217cc104802300d229e45ed8fb721221d2c3a78549088611247b28c871042051462485b718f200fc9f487b5216916de3de83fd08b21fec2db939a933b0b7c1048fb70892111416f80f7011e260c1048fb708862f6c2a28171083201b40348c55133a0dfc01f8dff27124fa48098463200a08cc8c0905d04f6281c06a8143043526760118a790e9e3f343a587bd04122f6c7db85f300c226741e08c031d422f945f08db703ba5092601c0d908aa488c718499da3c2008c53c874f1f9a1d2c3de87530a0608247db844317b615242a785450be601844ce8ea117ca2f846f78db700520e4c9da879704fa0a224cecffb0f4d260e07b8e4705be082407b80230b66260c53c8fb70e961124a1488211c7d260e2d982df041203dc0118a791f6e1d4c22184490a06491434e87a71c7d200e22187a78a46509a254c20917b509361e7860a838b09f40a893bd272103de07b82df049a080c1028209038a008c25494130fae1f643d98fcd071241c42a28443011e31741438e2a8dbf16e4a0544a9811e3174254803f1cc6008c3a687b300de41c409193d1088605c420b84910a46132c28090d3047a1aae8c88e2a89534e7c21193e11c71093616f80f7038a008c038874d0fae48247db8449088605dc41b8deb0a0e146c23d824d14da1a74a138e50849b0fcc77d8eef1e0605c48f081450996464481f8e0b1d3e1c640928984838b008c0e2820914f22f6c41b8fb7237e1d4c3a6854507ee29b42218ff90fae1a7421485070952) (q (ReplayFast.packedGroup 6 0x50c885837306560334069868f26224de45838c8d0c664d2c2278c96a6232d64988905c9bd342141fd929d010203cc2838de89953325428c8ca8a8531b2c1f585eea84b4d2c62b46258c4a114aa0ecf650fb2498aa0dc45f09f950660aa91d4a82f01fc6b154159e3a40eaa09c7d9084d48d6203848b02b248d2a02d11b0cee19140dc53fb8696182a9f9c46f253d4fb61c483870a8a110c87e4f49880210547a453b3845a4eca09cc13920fd4fa6171832ca7a709a413681b4a76b05548cf53b3845e0aba9d7d3a3070d4eae1c483870a8a110c107c20f04fa05449dc53a99f6e4e8e2248c56a73f047c05c8632a7374c7c169515d9e5219dc32384cea0eb4e94007803b20e90a1e94d917722ba0a1a9c0c269282d4de601184ad04fa4aec2a28017071203343dd80f326ef1d24842533584fa12b495d8017033a3db40695291807a4de2943c725223549d623e8fd6a4a715bc30387210b5501fe04a807e9bdf04ac0928deea3cb04bc9bb510993da28443828a0c86230c444874263841e098a85ad38b103a1f749044be797ce46c281ac7d71725310e20287969693083c12f43c1a7521d4a129c95d08c60ea203fc253078201fc84886cd80464294884407f878201fc01186cd1692152c1c487b90a06310c6b34c918d3a321a621c5d70d46355a5a4c2531ac11b361e082530046083c0a1827d219a1a746b085d18a964eac1c443c184a6008c1058c4307824a1c2a583891eca1f649318b488783310c101807f00460dcc0a1827d219a0cac3478c910a960e243dc87b10f763d942818f1d0e921f6493180a90d3a17242e883c1014631540139085010203cc0aa80d50d9a0652648cc4304a6008c64883891eca1f6493191089923080c13e8545037a076c0f98c5b25864422621c20b1886355a643c52d07ce1332621c02304a635842a583890f72140c101814304fa433434e85d10782507c85a4c378b6617425ffc02723c92fee330860697d7121c2584b498152388a3d3d3812411094e5a481f50f4e094c105807f004632446b38545206a40c25a4d0b50f4f1e9c129499d84fa4da2400c7450eb248aa3d3c0a30f4e07d410582030046498c3eb87d90e9a1ecc7e6806f07120e1c0918545088649d499690848f4f082c10180a91c460dcc0fa929104bd094e12185870046094c0fa90b525c201fc05480a3100201c45a4874d0fae1d3c7b28fb708862f6c2a28177236240c499a8da71b2236bc2b787a70b563f1c9294801986e44bc621425397b615140fa84ad014602a403f8253004601c40fa874d0fae3edc1218bfb1fc603cc4ce8beb100126760118fb717f63f8c07981f5214a388c351899d24a60ed42b78bfe97f7008c8528449190d094e0fa80231f6e110c5ed854504a64e6c7f180f30ff3051487e4253804601c43a687d71f6e028c054858700fe090c129939b1fc64e7c5f587f917f54e7e03f82532736008c05490a51c461a8c5ff87f980464e6c7f180f303ea3edc2218bdb0a8a028c05485c9274610442b79015273e16ac304818907be17143fc8982a7470ed44ce539f882215bc80a85ab0c120f7c2e287f9099d4e6e05180a90046429462a539197ca1d629c4c26904d60caa9bdc3fb24c6474c0424811902217528a9c3ab22a54dde058902ea6d33ef495d53678922341a8c4c07107f600bc3a58fd71f6e1ef48c45359a41e182a99ad2e11b754ca624b92bf8dae4a6a6bdd1e11af54a460a1827d25762e345c8832b002e066c1a69346a4eb12b46284c91895a355a400c5870046324493a8bfb204e3aac2f98401100126760118fc1071226742a293289dc3125c95e91ec97ff409c3a98503276617525fdcc9117f62ffc77080f5204d494e5ed8fb70a8a110c9295281a2364a9293ac587004632445fd8bff204e03d45ed8fb71dc21514221856f24a74d9c95251ed828a01ac24b90a301624dda8bdc38708864002897c51b1bd53d162a28f44a1ef0e6c488407f814601fa6cac65f0cc21cc2256c20f26d903d620380270e961d3c78e8fcd01023c9c6ca804a80ff02a407a84ad21ee44242a5802307121eec3a487b11e3a0dec848820300fe14a462a8023004e01340ed825f043a3c9c2028e4080ff31542a5802307121eec3a487b11e3a009c0259159009a03cc09181db032a01fc12f51098152390a87bc4ad216b02a46ad4e63841e442a256c0f5095a008c1fd901706f6429c7318c5aa14f008c852c07120ef1d346d9c7d724c512b607a8023095a36cc256852f01ea0dec01190770f76412c93f820b1ac2355c80b86c307ee1cbc3728d5e9b6736cc10590a524ea0e1c6be8443232141de07a802324ea3582256c0f5004641dc3dc87bb1eca140c82587d900de35846ae854b202e10a41e084ad0ba142969ac8d649b67424401192e11b6541de0119275187a46c46d0503f8d3a3fee36c872e9fb71efc8354f1b843a097a126cbb5024103d607a8f1b1ff6093410580a301523f6a811c687214d3f6e0118c5118aa31e68c883fb0886300e7ed8422849b028c1264afd8eb61f04835424d815203d478d8ffb049a315401192e118bd2bce40d8fc30e5d0936054852f06f620f40fa824d04be08745ed8fb7204615142218afd237a300a126cfeb0a5e0dec41e81f50046094c5ed80711f6e15143a5844323be31e43de83b50b5e16b42b191ab15e6) (ReplayFast.packedGroup 6 0x393a004c14507f61074101858700fe008c1de800922ae01bc42385450e9a48ec1ce91bd0fae19e494e847b12d500262c3841d077a01fc62e814507f6080c107807f0046018401380090a8a0e243d88f650d9a3c743ec837b0102109c0aa8e2f2536049470640098b0e051410181110c920024071c25d249900262c381450406044432483fb0d9a38141c38443040646f401381450ff206dc88b80e301e6065c0cd906917c20c045ff87451bc2042c004420f8b0e01fc01181431fc64cd40ed820f187a02a46468c111d9130f60a1807f00464eac3dd8749187a02a4646420f8b0e050c7f1827d06e601fc011820f203e4d2c64b501f8d9a44a4088420f8b0e050c7f1910b0d860fec1b9814300fe008c107854507123d9436687d9084e32b2107c27d0222083c6568443238d3f8e0f993349e830e242a285e89e370fd42104ed7839e074c15746118d7e14bc3084ec584be35ee14b8d7a9d3f04ac4244de987d617a48278c3509992e5e31f84470b711b3601387b10f763d9478e87490fb237a229ec50707f63f5a0e0c1c10a7a1b345cb4db1a2ca4dbc1dc480985fe251a0e0c0a303811e164048785045535fe205851f26cd070605481c09af70a541204b4588020b7a0e0c1c10a7a2d1473a8fb69a9b064c12f4b4583822e5c29e855d1689326e0588c93825e047a5bbcb771926144c64d4ca3802e210c5d2c18301a52d160119424838314f40118f450a7a07046a68023168a328c7118d7b0e9e3d941c3844303ea2e926bdc023204e01d40928c48974b477c0a28ba50b5616bc1da856d07360e645c68d7b07c20f7c8824d7b87d6457c26786b322b52f4689c80b317a1328e0e0814523b614f45cb83eb1f6e110c64a83fb1fae3edc011817708fa146c7f18ca29a9b0fac10981510d96413c99584ce972f028c5cb4ca9a73a034c13782ae972f2e5c6b04ca58a263f5a64ac491028a4d3a61cc02302563d043529054968b0fac8bb929b069e2d125afc3b50b5d2d165af82dd103617042f34b4396862d143194b9781522e5a5f0c14501624ca25cbc53d0382356c01180710e9e3d941c485451f6e11245cb83b517c230e46c383f523ad2f862218ba503ea16ba5d2c14523b60fac87f81031f8e47648ae4b97972e3edc2248ec518712e861098996972f07d45cb4b9f87be133a5cbc02300e21d3c7b283890a8a05148ed81771f6e110c5cf8103172e148c6af4b97a3be0fac5cb4b9f828a3edc22190fe973b0fe46d64b978c223fdc2648f2907c20f7c24885ab169615b48824b63804646220e0c0a30a7a505c0e0853980fe31720e0c07f004601841218fe3204e009c079874b0e9e3edc7e68f650886495c1c482bb0c7e070439a80ad019e11240a28e4e8383070429c87769537008c813874d0fae3edc7f1847d253a39122aecfb700463f8c1fd92748a7b028c0548ba5172e2e8429e820316c6008c037874b0e9e3c747e68c5b1c862e742ae453d972e14f4172830d024a04ac0918b9f173637247269177092e41fc8f092bd069e39548f6846b077a206c71b845915352e966b08b97814602a4101853d174232540fa8a491446156c8de8807174a211c101855b222e2d8c5cb93a3028a2f825cbc02300de1d3c7b28fcd0e963c74423802720d205142248e3f172e157264ac1f51492288c2ad91bd100e0b9409181250256156c0db819b222e46e45f08dc50daf1b5c83f4be18ab606dc0ce819b0036004c88b91b923be4f4c1f5911323b6184c8ae844f0b5616bc5e8839b0b092e9605481f50ab64f4c40391b923be06dc88b91bd0026066c6ad8c31174a41f43a7874d1eca1f5c5f0855b028a444c8ed8c8b9aca2e4c6b34ba585ca048c092812b1a824afc6ae4ba18152028c645941700fe008c037874b0e9e3c747e68e4518ba2e845d2855c991714f403f81250256358c03f8c5d00fe01b40138e451c9e4a141fd929b2832498a61ac12325f10d7628f835c982702c409780cc8a7b02a429e4c11a4ae407c8d84bd1a37247fa5b8d1b9232e17a25a0c473253d2c1e1d783a4895b156c256453d814614f2400cbd1071114f629e8e290a7a07d4711820300462c1c5a0855b1492201c4008b71028a30425b8c2030ab606dc0ce801b0026288c8dc9117037a4f4c7118b7118234d2c639480183ea080c7118b4107f6008c6088801024601bc3a58f1d207608740c3825e9003080c5b18e2300464fb41fd87b317022002608c0f3031a3c6c7f34b71a3be184c8ed844f0882446c2d785ab07360ed25a0c07f1c552c1e61a8b070246051474f8846960f07d4101807f1afe2924511855b100e2d046bc8e9f160d2d06101855b036e067400d8013222e06f48dc8b4127a6444c8ed86131b0238bc88d844f08822e4c9f085af0b560e6c6bb4b0780460e1c4238f65024e1f646a291c31af514f629e827d040601fc011814322160dcc195868f27122c1c36086cb1822304c6458ec726f230f40ed874522e61ecc09383871be6110c5b84c13828609f40118c130a8a0e243dd8f650e921f6494e8ca9187b008c9bc81db24ad304e088934b1929304661e8b511b42044493085450166455c06680d3024e05f421b907f1a992c1e1018023194a30446098ed71b6204441fd85452336200229ec2030a7915761fd922a8a7b008c13e81f5037a156c2ae81b50a7a066c00b93d300fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2b4e2c7858d15a54d2620483e487431ed400e83a101de11aa8d0c02123414a467e485d6a48f008c9018993908e1d344c987d71e35471609188469ee705b40b99396965702c4501cfb5269128069238b2a93bf471493149d79a0e0f7c97f4995881610ba4c9d3f30e95264611a8f1286172644185830d060e28fa185c99113e20c2c4eb499186020c1417e89de86d3070c12281e486cb09a416082ae85030da41408364915b0c2417b8a3089bf22e423c88ac89b7222443e82451119136626c8a011326137c50544d989b2264426b899489b3136426d8a0294730ba418182fb14712b769488f7315ba2a228eed1dd28a94a4636c9438a4cb1c14a1a513f87d644fa0f6c1ed25212ae603592648d0b0ce43424827904e2ae27bbc4071eed51662919458a8a3155ca28518d816246328b7c49922dd501e0b99406a71f00d49c754618c8e31f28bcc211149103a6074917897e30cac5f840838802020a4f0c41113c14b660a892d8a1431054850534982864d2268fc54f1a3d45d6035917497db36545f652438806490a8c9c3df2325517e34883e4a8bb28a49838aca80a3078c028545b8436288aa2cc491155d4fce3de93f2a8af00bc3728415222b182c302821d0ac64452a16c3fb285915ce01c857286b31bbc1b68358a8ab240c715521da43a12ca8dfc023237d514e10c903ca3af154c8eb5451833a15d4a0b544f8d7e413c89f544d82824542a25c2232425472621191c9210951260d980d0a88f08642f554459f3a08daa21c6051f3a3b7a9eed0ab27ba1d62a20cf57218149162d99244a87f0f5c2f3543d875649228ccc4072331435e86b9084a28f4a6c8a3917693f70fec80b8001242527de14a823693eb27d44fd847113ed50ee88d80cc9d3b081474e46178c2e27549cb54399ee650e456ec70515b950e637e8a8695bb1c2c56e54378dfe29f2a1ac6fd0e0629faa19c2a10c62119aa18c255058e1ff23c3c7871e4d50be3a78f65213950b62878421238a41aa89fc6bf227d50ae07b80aaa66f1274035837f266d50967fc824ea467008c03084890f2e1d2c90140f58e963c7485580f48d0305a491945cb8d82484229bc5370b961a043e5496187d625822a0c1d10a821602861c40508b2430c94f541983a2007295ac3e90bd91896058902900d6185c4ea8f571ee2189406480fd055e4e5c0cd81b9003a194482b462581623d5c8a085b708a610dc95a46178c2e18924eac6310c3e114a4a8c989130a1c0c4bc4927924e27544a8894305d225124a8c2fb05de2542a0bc5bf0a854fe638c8604a7db124485d8fbb0f5d4eae79691d308514e8e8b3805ea70b0fac35f9210a62b2a7c4cc84db1569480e093806e986b009c98a4ba98c8e19da5d1d20326812e6e03f832a972b0a7c14993851736156c1004b7f828e454259fc61f0c6209a4137845301a52c5630f863108a64d9a195cb15161e2cfc1958fbf04da09a45b0c20303750cae5d18b1506562dfc5d18b15167e2c3c0118b6100de2e543a683eb0fae482487a8ba88657050c1954b3f962a2cfc61a8b0e967f2e8c58a832b0a8a2c3c011838922ae3d943ec8b3f16c304940958b6101ce2e5259fd263012a2cfa195c26b04d20dcc109832aa0cb10548324b0f813a2c3a9a7c21103ea156c0de4b9b84da09a410c81ba970f09a413793f8962b4d3c5d18b87162a156c5cd4b87a74a076c575802125822e1c96192dd16754ace33b85aa978705c48094b15962a0a7c1498587040210749c280aa962b0a7c149858704021074136826b04d202340da81b925ba085c2f083b71482297455982f3162a4acc5e1538983c64b0a9c2c26d04d208640da5379a412474c85552dd80d209b4137837f25b9039e09a80e6a6df16f41f5920aa6cf04049d0534f8c3e18c4134826f020203349d0814508a54cd604880f6a653160430453118fae1f543a68f1d1fdd4be610b832c80af015c00e523b8046455c038812324752c46588820516fd0efe1df922c8e8f085c2ad8746a5bf0bfc1768a36a57f019c857522b82a248aa8dad1b50e9549d6010934aa4e711dc210522b8d96045a8ffc3eb229d2c4614f829d05260a8458851ed846210642de8608a15f09b4137837f215d258e4b182f312a1039e24b80e68587033c16180d2a3b30fac89c86c50bd1475e2ac861297b300fc209837f00d22f628cec649251d2f665ec92cb270900160029246a3371a748015189a1ba133a29fc53f0afd3fce2a28ff2a2cb1ecc088515d8ab249ca48bc917258a2a6a3f0c01f04fa00a46db804b03b603cc9b447db8e2e1f843ed44ad83ea12b274bce970f753b861f58ee0a2b71afc2f447c387fe116498d86db0f861fc42705129a63633a2889d19d2635442e98d8d34a0db00044e0505581ca11aa588cb11161e0aba81dc3f907ee34ca7cfc61d1f3d407e01187b31e81381624883eb0a4238127f1c121023604cc16e4ee18d9604fa702c6bf13051ade35b92de8c5718843154de1828635fe13e832a987b113c05980ce822309f40884c1195622ab42c689be97c30fac8364a9b937206da004c0a301520024a0b807f153631723fcc3870d9b110c64a439d828a3b82107c3e71afe147c3a587b114ed065e0f881e9055d04461c483870a8a110c9dc40098146070400494168217445c8344009801201fc0548e448013008c004934b00fe) (ReplayFast.packedGroup 6 0x75c2c044c5a6364ddc3e3436384121b7411180011e950cee34486430e321b3a19bc4c521810bf647e847d090227fa15cc06b006a4e9a140c43708a509ce0a28e7681cb11f47db40bd956e02f45228aa501ca2a9423d80c9152902f655b8aa514ea1c3c17e8637057202f41398791050102f655b8a75154a0bf431b82b904e61e443d4824314ea0bf438782b9137a0d8c4cd833706760ce45138a6104d602247cb80bc85fb0bf44b7848108f624340638a9484b70b1c12d837c81cb120448640bd917a22ec23d848108ea2a544868a9d205a19940728435017a25741579419236d1d563aa8072a9d725741d454e99ebe24128b4d1690115539e00880cc85ab043406b82d4863f0afc18f837ca9cb198c0ea82aea9c718140ea860aa9c329bc55982ed14b9537e2a0858107060072a6ec5bd0c0911a6227845108d127ce35685e693df27bc4f954db8b7a0fac20c925920ae2fa479c51d7a3ae3ce2a6cc4490a39535e360827d042e4ae2a17c023285e29e2a6ac2170bd1534e0118a78a92f1b2ca4b54d1892a1a2c2675497875a4714a4b54cf8886533613e93bd2969532e13e8217066953261fd8fd4a98f2b1c564870b14f54c062979300a2bb457489f54c5831e017aa61c3fb07f235427e9c50f1fa5530610488369fa73f4c53c54bf86ea0d7a8aed15d23b552f62d98796a9770844403529797d24a5a568c6650cc60e8a567c69d24892a0620483ab2419285e101901e942b2b3c568870b1501284e2ba93d493e30fa42f545d98bb2177c1f249ef942627c437e89ee94271c143808a1293e7285c4f9870b1429475e24983e107aa475aa5cc2bf058e06e2888d1110bd952de0108738924340dc10b8920a96b085c989414d829a4b4a8aac6ad0d72415a81bc6b50d8e415a7a2c4870d424552526c68b206d1e7e151829504011dbe1f6807889eb008c36583ad0bce080c7a2434189ea293216ac34105aa057c3b7879e865f0b8c19754b38b7a0fa4a2a530d89224c32990c7b71eca3cfc3ec9321096152c61fd934b246e475600091d4a633142c24393188ba708242e944e589ca087436c860aa95f00e41d7805ea95b125ca55c0b1232d52a621e83a8a94f02bc9cb54a588ba0ea2a51c40b09320f922acc3e90ab23c942f651c587be457c8bf46398a42471229bc6390a6d492e011924aa9430fa479850ad804242b28d0c027234142b68569256a93f010c2bd83a6a43b145490e5341a41220ac9a0524ba5fe492aa4ec54521d9526e01392570eae3cb29e0c66912d54cbe0118127091248b2792c6b50c65310e0318c42867b098419e8f250c791306260932ea6d71c64907526f859619d2553c34b1dbd1d9613e93c08c7b18f455346418c8e4cf2194c49b09f50ade1948f8e85071c74190837c84eb0adc3b287a9050603e2077c0ef24dd079e320827503cd4afe3488f990bd9410e1e28509247d1f0e28887c29e870fec1fc8cc49e3f0dec1af4c8f897a114a3e9c5b3080e1f4a61ac58703812e6e58e92bf1795137e26f884e961f3c7c61a49cf9e3a4a624dbc6e5191d20c60c38a86902f2de40548b9b161d203614f829304024f4a3c3c03f08264daa3bec4170a4605c482147739e86409a32bc9b7139e1c04385870d159d18d600f8f2a8ba716cc2e9880d102e3c748258f2d000201c215ec635057a1bf43be88310cad1b7611184070f0d19fe1fc85b30bea3c741118f771e5a021412792e50cfe0cfc00284dd0ee61b7279bc26904de3cda140c7a905012e6e5cd8b8ca9330fdc41b527386562e323cac20127490da624591d08103008401383fb0846484c8e492c30faa070c15d8f1d06d202043ba834301ae1e527e0c02707f61d143df87d7210a49cc1c8438b80463f041c5547d92f251f44c25497973e0eb2a4ac34b0de9524e1048e14a3930fec8e452d187c64b42a48c3e107b60072a47c1eb28f1523601193e49273145c2848d3492430f2c1ee85ee85ef248417b8939125a0914707548b8b42192215ec2bd0386079a4c6c7090dfe2632a44c5870b0226ea4bbc97b12ee163c4914825904a2aa2639c3d107c21322625cc4b184e049463954879c1e04ac0948ccaa90b0f241e68500a907335471354819c5e389c2898e2283a70d240e9938090cf219c438498f8e06263aa3fc97b12fa1bf44bf53e7808610449f3547d8e12261a433c86708f621aaa3dc86710e211c44345475a8ea335c68281291a4d51d6a3a8e28a8f3066c0db547787960f6c2645475824a04ac6fe4b9f879e2e7aa39c65f0cc21caaa38c55b0b5d0bde4b6895305ee24b292ed0950afd2b5e4c2925d12492b5608083bc955b19841a59380904b209455649c993922b5c56a49bf937e162c556546f868e0b72a36d46d040a082c745546d99f2081c698546b82b2473a783cf072461491e0939246a8d304047bd54678b8a0f92a32c1551869277e01789df210d42ee200929f28ae11541ef90ba841f124410754639f3a483a39dc0210e76409a88ac02f08024452a2ac6731e9e190c2f341ff83fe1ed4232843b02411a4634886f0877f11241df8fdca38b0fac24886bf12c2133422191c4847f072c11f4f3980d2106479c54398a5e1afc26546e98dd20d4c28051f5879e47d2a1ac37f07714fce52782e714fd4d26316862709452b4e316861b08a5272e1bf934893932b4c4e485891395)) (q (ReplayFast.packedGroup 6 0x2d864f9892196c22484466848111a12d8642d886308ea215a4f9c3db07020f4c1bf8465208e03b4280492188f211dc46d42b388e611bc42d41e78566079a470c3df1fd9094e15082528863018421848dd88f649a2456c0af25f521de2e089f290eb052c98048738702528a141c34b05051ffe290930c8f270fbc991478f860622b23a0c023071115562aa911c8e4f1034906435d87ce0d720f6c23303d91a7e3218726868310ec1a046418822527a041c01f010503d600f80f48c771004a2b458b8b66347a2a8c03d20e9094e14c8252897f0f3c8c9443187ea37ea1cec3eb289d0cf629093ec81cf039c1ce431780b60ed215ac47910bd0ac61a382bf062e0df206ec8a701ba23aa130c01b03710376194942301ba190443982b5067a0ca41c1837f124223144708bad1e1e18ec45b88cf11c63d6432e84310b1614d488d889504c20ac43c787930e821ffc34f8550867b0ca4322933d1242231442f8bad274d037632088730652037419e8921252622dc1e994350b364c7219ed4230651037619480dd28450ad61c08647097e21d422940dd8c8221cc1948921111e21dc5d688cf0cba037445b8f5910fe446c15a81c3067a225225fc381097e4fc2439c3290e162374439464186520d6c5b08123003250ec320911b01a550ee0918019287550d61bf842d07654fee9fd88a6a84723ac38688d6a83319341c084528d9f193c347831b0d9d23760c488dca813235c38788e6a7f723bc38388d6975b0e041bf8baca7e3191c229487586520f6c1e5801910ea133c38588730c8250ea9d3c473119d4dde38188e6a683096430552f386924fea96cc18d00bd3b0e2ad85e691e306cc2f348dd9d8623c438788dca2830064068510b88e22332849c01b0ab606e2647c64d191d41de1ab823ca01f206c7ba834f21453d8610b83dd079617b2769c18d030e0332761c70b0e1a236a656c17f01152ebe14b8f60975b13bc232458b8b1621fa31ec6610d12415a158c2b10c792dd61bf8b73876622da5b0c8eb11ce1c2c453492191de1c0447548b38b4222da457c48927e122ae33182a7055619848074329865233c404c8c61115e4f8c45548af86fe38f2194c32906fe22cc05188af00f607042c383b7116d22ce45988af12422d84200802318052d8645788b31242264c0918b610032424a4c9c993243d24861948921024605144248ecc924324845b0c06d115e01ec1948101015522ce03688af00f60ca405581011166248600c80cf019a110c13e88fd1f6d22ce457837f06523aac0919077243d22be45780951acd22be4558d6706fe38f419480f70b920cac0478e1f18c20c4445788fd1cc22eb42ad8920915f0c4493f8bdb1f6e43cc3a5874d0c7e07743de87d7268122ae1948e4890a320ac873439583c6526a194cb61014a2dd41949435116611bc23e88af25de2142194cb75013e11241ca832916e634b21cacb6101520f4c1e5842f16ea112465688ab00362ebc1ca81db0b4a43cc101931311f90e560548449195a00841ca854507121cec8ab87bb040623f40918e978e921f821cac029003616ac2b181b7040601c43a5874f0f7a3f347698394995b0ca41bf8b731d692ebe5b083d3079610bc00d8bae96eb0ca446248ab86fe02945b0832900362dd445588c907722ebe7ac911b0b4206e25bac0a506522ebc5b9c14516e92d86194801903121fa60c780ce86531fa40a2837f014a110c04f832900460e1c3dd874920961fa41ed8c870706006c5b986cb16c23db47db8203195a387c0fa92ba995b080c1048ec30fc232b25b9ce2f16e602a447e807496c3006c011807104064c4a3f4c09f0652110c1c0801908a6194432686530fd2450401183870f76412c054818d00e2080c19a88fc8fd3048c00d8023070e1eec8258b6100e90ca6052838100320dfc68b8c2f00520084979832908a634b48a091b101e63a5a194c0a5185e00841bf8d17166e2cd422183dd07b60f2c1c1801507a614b4643845125b21fa43678689070e1ec43de832922154bce0a28123014a30bc010837f1a2e110c1c084531a5a031c0978647236233743d884890f7a025c9168cc7253e11dc23a88629193230c464926987020dfc240847510aa4aac45f50b98c961582706c449265d2dd61ed83cb25e52dce17283db00320dfc092812b012e4ddc5b9811b02aa2dd475a802f080238340548e1e9c1b008c10290b900e12dd61ed83cb0a5a132422180a924d12dce1ee83db07960e0c00a83d316ea38045b98023190e14b4264844308a241c43f480090f763834a118e1ea4d349a470f537787b60f2c00c8da71aa614b48a45369882e01a424d9466a66f081c70952fb81fa433a8dbc1a700392c1e01c8b0692c7088c695495992c60b9c17f89589f7701ac24b91fe86534b5c7dd8328a2c71b8434d4f978b7a10343054a45948a458a7a5c3e925f52ade26380cb09992aa606a940901992a762ad8cea952b09f410b814326d129d6010927894c320b48e99208948b09bc05c9260944f058c9be4a0d88ce4cdc82349ff804e43622bec3990af91476243850d0a3926fea718f890c0926f6331865f18211c9e393926e93371264930496f89364982486c7b31f8123f671782051c3d22f60e08d70917728345088703140921ee1b089ec8f530a8c2c08f9c8f23192443d80d08dbb26fc55446378072) (q (ReplayFast.packedGroup 6 0x227e21f9260912b518ca6e488f8cc62fea31ec5bd083247b492c856b0c7921fe221890d1da121be26491f51fee49b45f4485f86961c7490748558dca26fa3d6d17d22d116762ce91788eef0fd439c8c03121e0c445d192c10a6a18fc3ec81c71f9a1ddc15d93428e6b12448f946538e72300c31f882a8c7b00542de841900d20fac8eb91048be3187425145a7a96a0f6c95d459d883216f49a78231042207d4305825f0d1212b438e8f8e8b3306dc0de819d0ca618ca2b0c0150162007226bc12f22690f7613282670e690f6e0e685991f110f4e35f83eb1bd2080c4c1923b07be52721e5c43b087a453c92e43b18ca22fe21c1c0f71add0e0675085091d4504fe8f4831b027d0dfe221931705590d9e2318572850f0fac99f8286867f44d485184a128dd0cee00a918f26de1eaa19cc59d1f89074600a81d103ae0072192c01506aa3b5a18bcc111ea24932159c0151dbe517c37a426187ea4a9a0ecd24d1f12304206ec4872015024e01b81d880ef095c304401b86ea1cca00cc3f51a0e49da00ac01b002a017445b4015862e006c130801901ba22dc39987ad0b4e005200dc38106fe01dc955801b118a22dc19288cf08de235a00dc01b04c2006406e82b30cda0f6c1e5838108a6031c2668325116d01de130838106fe006c00c80dd056601dc823866d10c60a8482b84650dc614a4397407790fe024c03b81c70566006c19d88e281270064453407790fe098400c80dd00360acc336833900ee217c130801b0032037415983cb07ba179c1e9833f0486024c4678477116e235c2cd842d0e3e181407b823a867f006c2c382610032037437d83668677166c45b433987060e0419f833911de3dfc44f42b384c2006406e82b30e59024e124888e803701dc00d8b75012619240dc401596ea024c324801507ba0f6c1e588b71b62016c8a043298042472215ac15917fd0ab621191d5180501de03b82ad11660ace130801901ba22dc39988e7064a2eb415a42ad80ee098400c80dd11661cb2049c2610032037445b842d0e6501de45b8b7500ee098400c80dd07ba0f6c1e58381002a0dfc2168db10e66016c32286790532411c159407786fe2dcc1c0865108a60e0c7b6844304c2006406e83dd07b60f2c00a83d30a5648347a592b5099a2adc43187330e5e3d846d8820300ee19e40498fb7153a0a4c82b86e1112a0dfc7078cb71a023cbc684401984c2064c15680191da60f6c1e580cb099a22fa192c42d24d10c8e0e58608862f22dc2169292855b00640c68187019d098618b8261116e10b4156864d07020dfc64788c910aa236c23792ab11a10ab6191831704c222dc21682ad07b60f2c1c083d300320dfc19290df1b2a1a2431e89710542205c823824306760ec4490832901e62cfc069809f012e05f443a844309fa135c8ee8fb689af0dfc5708b0916322c8c01084c486770e041bf82a1208e0f741ed83cb002a36c402d8920865324840638c8f1a3d0c9618b8261116e10b4191871d13e606344904323862e098445b842d07b60e041e9837f065237ec4758689292a0c8c5d2863c86470c8c18b8261116e10b41948dfb0c9a061ca3b4323862e098445b842d065223ac330868912e237ec15680190da6506419180d284c34c3c321911d04c20ca418b88cd27f5098613086430cbe0ab418b83cb07060e041e98725202210bc2b085f1274909865b0872507a60ab419d83db13e613ec13083251c4e235c47784d7119d0c96977886f114e0bac44f42618c860c5c1e58b610e4a0f4c21785f1055a1584620801b04c20c940db4c4181520c5a5b0c2ad06760ca45b088cd062d0ab618b82ad119b10b445b42ad855a1a24466910b232523364668329055a1a2433083171bf60d2ca4a8f59206e02a40c38c4106f93d661ed838107a60dfc5d2c2a102fe411c27e48cd855a1a2433089710d7e4554a0c8019174a4e82156c8cd0d5a1ae41569193052619e446686ad055a197c4b8831707960f4c21785a721250ab61e988cd0d7e0f6c1c090df13e6506427d8f5922aa0ab40c6928e9eb3061c59f48dd80ba097410048cd865223ac5b08328862f233446e83171eb24fec1944f5991ba233445b929300b64bb435f8f58a5db22dc46688dd062e437c949805d0c8615849d291930d5e4bb22b0c3830b421582977c26b0d1e464a18bc187062d2d8698793fa862f22dc00c831724d22d8432f80cd12e21abc88d4b6191ba22dc93488cd16c10a6e14d82a706f90c5e45b837f062e23744668f58a5db016c7ac48dd8032062445b926911ba033a8c9c65f0c86415a466c8b706fe464c46682a105263ee493492ed13aa12f4490529386fe0ed2934c37f062d464e45b837f062e19843448971228121de2ad8876a27b088c011913c91d723ac47750df9bf61cc4194497187060e0486f4325864a25c288ec63d22170a4c97650df84d241d632786329a3f347c4644fed8d12190c86f4f5993e650641594dfba812229a647c85511924bbc6474d1f91b611bc4684c8f88f6442a620c019188123ae9bb88d691bb0e0464748cd8c9a18f2461c2ef1c4d22fe1c0865308a52256475889505fe229a431c65f0cc21cb215ac2b5119d216e70982231ab5215e14c82a904012156464885508fe11f446d485590b6237443142b3917e215c1598854917f22fc1598477118522fe466847d117d) (ReplayFast.packedGroup 6 0xb8a55dc21728511e8637587a08cbb196432e92149193533470748b7842e265a00cc90f27c2481c00c47778dd63e3a29bc3d521450e460c48a62803300641fa93c9236d0c461f5900481b7113c0a29044803350b406d80190eed036e0a68ce7062250b41c887770be60fd499d87d70faa1f943d98f1d0f7a3c848cf929f23560d0c22d81c90892452c1c28db10a96036a1c8c14d19ce4f6c188933b0faa1ef494f845523563c743ee87ed0fae1ecc28a814d19da158c18891af1e4208748cf81550eee05349058c1d116e23240808cf10db23f049738ce08623053420e83110b920e4407b8cbc8723053418883f527b6172420e916b01ee145421280030fae32fc3f287b322963e02188c14d0eee0fd420e832b23da16f41888feb0ab60e440148abb27b632f4692806927c2109c6968833079a115e92f86b91dad0e462c3814d22d640dc95a83f50a2a10843ea87bd0fae1ecc3f2814d15c62b7c61484491fba0e14000839123c2115c60d84891b6214dc2584311829a46dc9ed8310a377050c3b251b7829a46ea5f5c50b17d50c461888d26a2d732f40478c269f8309f40a180cd01aa005c22193bb29691dde0a68cef0eee028c90493e122d51dde3bb91b7083a03da3bbd2c125de3f043bb93e3029a46dc0fe8c1c8eef4bbc2e493012396090c0108776a3974bbc9808029029a472c0a693db19794c068db9207814645aa8dbc14d236e00bc8e5d44b19bd46be0a68cde9f834bbc0a69301240e33048e5802127c24d0c7e0929d08fa46ba980c14d19d6053498080a313be3062980c14d19be05347978cb2a38b105c24883e5028a471464a52efa7c64bba885c5c122154bee2df93d4a5df023c8b551d3a3a64a62976c1d129bd242621d846491f723ec02e8908a583053467752b5811e32ca953c08f1969232620a850507be183a09cc0b11e3a1ef497f8f21233e46ac1ea821d02aa158c09c88c902414a5e71391e11a894a4e2a28740a4ef0d5c4c8526d88862f827c0cdb123c232c2462d0d11f010f7624488c48107007c01780610e961d343de83dd189a196c041422b8f0608aa934c02327b149767ee8d6ca47f146c7eb523d964a34d491dc14522b948be39a87af028a30f40b69046a45b3f74695520b829a33a481b8ce6a3e73f7465e51ed81ee330a8f4c3f5121e1f5478e87bd1e4246ac10f8652a3af12448eac145227d1db6356872c81b7057c33580db0ed946ee91e8cb2a17f42fc18951b7829a32ca00cd1b7092210542918018a36f05346744397882a00bc78e87bd1e4e467c10e81550c120e5c78a51a78b7a419227bc02f1e3a1ef479384f7233d46961048754a2d7053460e413d8b6204f28a5c3c522d541ee377860a896b121c28584b5238526de07b8d54917f03dc6b9487fa0ae26da0a7c8bf238504fe94d80b1092e053c1f6817d03020334266813f232d05360a6808d013a3554a16914b20f602740a68e17004221fca2c514b813202740a68c4ea14343c462c414da7c6026483d814f07da053485084970162452c94d50a1a0f64284121841d22aa31140178a6118be243c3ea8f1d0f7a467c878929f02aa316422a8f14a143514c83dc099214241ea815d02b23494286850944d06220fd421187d70f66317446bc54b11ad428685091a690ab105442a51a7a7b6316a850c099214140de8e187d50f7a0fd481b51419fba368a850d0a12282469c9ed8c5ca1433f8485051a7a282393a8d1d06b1dc9450604c9140a3270f341e486ef02e614128a0c09d228241ec85093db07ea108c3ea87bd2356158c78e919f02aa1f5c8c9942d18b1464e3f291e12152311463084890a321a8491f517d81ee30ca8a0c5c9083a45048aa5175a57a47928b5c51508924f128aac0f7186145069ed907aa23b47846235057882a415a885c49b07c942869f190a10132317a850d3e30132023404e90a0a1d74f7c90450dfa3c23772850cc4f14c230c250fc245143d424e10b936c96d31984058824d1f863dfc5b484370271423e1ab91ac9e9316f47a4507ba7c6315a836c0212585415e24d85c507c940de8368fdc850f0a1c6645011a536336a805c415092240641f6806715c217140a7846923e940162de90ea9fef10747b6c0f71ac53d860328d409eb30ae41574f51846e181a7a5c41d1e734cd46b14f33a366046a788c41b07c9171e2e383e493e702c48c689f29e0b105492d90189daf10543458dfa9da715aca0b4dfb882a496479a83e49b6301948dd4d1f8b721e6a647c2130d6a4842620c0c9037113de0aa821d214113b627684f70e61005600a91b68573005415c4bfb802a4da22ecc0150bb12fe600a94d0975b005494b4a4d802a2932260c015098103ae00a80ea974b005476b40ef802a03ba02bc01500ad037e00a80de974700549984b75802a3ce21d0c01507412dce00a936e96c300548b54613802a184a420c01510812c2600a90048d1700543454ae1802a482a0e7c015039d27ce00a917492e300548d14921802a469a486c0151e6523be00a8f1087cb00541f248eb802a3c1200ec0150039239e36588e391c6080c8df48e3a03e1f5c48748db842e292246bc449070923462de83f5121e1ce43ea8545100e4bfa467d22f0709233622488c491933f0c30348c58a2a423c99d48bf800e1f5245bc5bd0c7522ce2a5907b0845229e22485152459)))) (q (q (ReplayFast.packedGroup 6 0x2ecc5bc855b22563cc46b582030802020c93f4e978ece00646328edf00323efc424909d0406048c0958e968ecf00643b38c54a1b30a549074767a3963b7c86c91cb1dbe051400c8e43003e1d9c87c8745040608143d981111c45436601483eb003216f42e485f30b0e13d4711820521b1472e00c8c5500323efc424909d1d3a080c0918e978f763a5c71151bf8ab646ae10b8a61002e4c4a8bec16509ad3d268f08dd282733b7c04785bd0032427442487b1024e1ef46ad906b02723d246f850e782e620ba86cd27f21e61cec7db874b0e9e077431f87bd1f9a20ac87393429bf7415c6fd4f7d95fa43c2257c019095e38fa546c74b0fc31ef494f84591c8112be7be838d151a43648be83b70b7a00642578e230256487c8ab874b0a8a52ec97f44af80460064109814312d212bc09387e1189112be0a18969042616f405891e11f6a04e43d890710e8212ac2578545153e2acc403871b222945f60518a8ca1b32a3404e89929efb00647148a8d951a3d2e00c8e129c5302546ad45a78a82169a3f0c7e10e921eec0884a8d803238fc714944d132600645468f219d3a388a546c019151a39d4423812723d2370a76fc0191c7d38a600c8e42951b006462a80291cea4362545c9ef04962a2ca1b8a8c98ef02cc05884a2987f4d241f2456180d6158238dc71b241d2f46a228608974b239c76f45f18be21b425d1cac7085a2ac22a8c19d00d21544a1081b9174602fc061902a8aef20fc20c925900d215445d281a704f600545d180bf016602bc061902b0c6646042bb8f7c974b06e44cd854127f1277e20c80690d163e3c368861b0c86266c7d583b91049266e0dc85411391264e00c8ce4921f2dd45fd899a91cf0a8c7c48f9c91c73bec8f08e0a91a3085c798478598a204ac62b466b824e3112218ce29189d09863eb842283931064a218b74829b02540044019a7c610c40a688d1003201ec004802f04c22e940e443f5a98231720e4c01900460fd44878c03251a1f5431f8f1d0f7a3c848cf91ab06860724415866b29821e12468c019086201ec0a6800904c20fd4a0f921518d9053600c84311326048c03d8c3f04c2239c471814d0382277c4688c77024a52b462248d18032084401188d0974b512c627414d883a10c403d814d04c202aa218c01904c20fd42188539004610745e88ba4886330fc00c826111ce10c46288125188a20846184e29840a314261fd3e3187d36ce0ed9116987f481461f410b8a8a042a61fc26118ad2f46a60917c974b03dc61f4b81974a45a25b1c6c7155126de05b8b6089ef04044ce4261814626dc5c081fb09ee098400c810117a2048c5b1820b8406082c68fc99d1c1d2f4600c8993136f13dc13085c9083a26da5c0c4f71c32098400c83f5283d298613e8143019913de1308019041246fa226c3df09ed0986051844d00321074917812304c222fc0118db316c61ecc101811123b915960928e2a84c311341308a611e951136051844d1702383c00c83f500464b02226c261089a07ec2ad909324121f5478e882d240e0062226c261089a0cac5c0801924121f543de83f507d6008c47191bf18064a343628203040a110c2a28e2917062f4422a8564970311344738018889b09848e5922f0ab607ec8498587003201f42268e0f02563852226c019004601841fa8423106e300c94687d7040a3fdc22684a7088e2e0468f51cba45e006491f91cb1d06049c90551cb84c2472c70a523f8032008c091826107ea300c94684430a8a533400c83f5004620dc1028e2900320fd4011883723963fda917c431003148169348018a3970fd490280011fb909860518260a263048c0958127170636fc89886329e3735e409392968ca7050ca5a827d02023ef22c4c44f09910986329826100323c6c9178b6323963a442c491dca45f3c6c7a5517f820248ba78dc65304c20cac00c88e30d7e0fd478d8e1f1c3a156c1f58f31040648fa78dc01911ce3c6c71691be9e37006447186c50ab60fac0fd83f51fd63cc48ef8be904063f5c7db850724d9194e00c802304c2161c1fa917f23963c6c78e87bd1e4246ac0e486529e3700644c987b10faa41c478d84ab1c29472e2c391ca9c5b081471651c783f6424a7fbc2051c4909868d78ff704c200644c992151d22162471581251bb64784a168e8a8b1300644c98123071a040413e9295019a110ca1680e9238e3a2c39a8e1e84c30cac13091cb1c31098600c88e71326008c1fa8261256a383a130c01911c61b1435f869d11ce0fac01783f5121e2ce4938928d04c21f5c3ee820511fa091c2a285630b121fb497d871717062fa42838be49fef46bc7fb801911ce008c1fa92471c1e4b0621892b59806049422193531b79491e00c88e7240f0fd459c8205011e355a8d7d17f235e485400c89931d0a491c09592071bb5485600c89930246008c1fa890f167208143eb820322cb4594715520b82563764903ce0f23d304042db51cb8032008c8f451afa35e472c70a51eda9ae383a8e5c019132604ac707812300460fd494691b798061514a6751af8032264c091802307ea243c59c87d7040608143d9934d022238928bfc08f0032008c1fa890f18061f5c221874d1aba48849a98d40a2d71d343d990a3822240de091921ea00b1b2ca6a476388a245fa0efc1df0ec53e063658151042e09f41998335068e) (q (ReplayFast.packedGroup 6 0x46b48d3877694ff090c40b8411045a4ecc0b68a7e8f1f0d649ab81ab0422090c40b84110b7a49640d89051207209ec4ae801d25fa1e3c1bd818d1f1e3d5c067478f86b24d5c0d582110486205c20885bd24b206c4828903904f6257400e92fd0d3a028c3c7809504be087411693b320ba29fc573902b211e06041d48443157e1804398886d1af2520a9abc0a3082216f492c821126ae46f411786ef23594d7e2ef8f930d16004c0da5357814610442de92590486205c10891bd045e46b41b686e71f861bb449392611c4e38bc0598513019a0ef40c78a9ea37b090c40b9039019a0ef4441c64120b90d663c784110b7a49641218817042243d42f483d11eea220c8de8359207242549ab82ae86b308bc0b98358a6af417487c49818dca14a43984883842217a4208898126ae08bc7c691ad030606ec42186e711054d5e4c08211237a43d41e885e9014610442de92590486205ca28903912ba42544b882af20ba05e40788461077a4cfc421827f0c661ab4774935583122a7a99fc64d18f94cc65658ac70e0a29ea4c0c2110bd2104452c8f8d1301441e0948cdc9af30fdc0aa8beb189635e488384210a2638040928d2ca20f4edc3eb4d79a6f635e27c6c22f235a1b9c7c64981882208448de90f507a2028c2de92590486205c81c9323212a4cc2492c9251302261252cd10714b14cee208860507361412425c87110d211e44255039801a005c0578197036a09ec15793b320714c8e84a8a7f855e257457383a5271e0ef252cc0cd243206f406981f3110226c61de83a48f1f478453f435b86b626c43c78a3f05de296298ecc7d20b12dc6058930d148a3d5c0694a7f81462dc2527c1c11a710c0e4b6892d0606256a4edc1b10bd10c264ed8309149e0bec53f430986120c0c51d49db93b6282417f89eaa563455c6964b71882216f492c8243102e0844a2880b1025e4c8c5b8822f02ce157c5b491aca0a308bc98e4a3990864ac4828435b86b628e44d85331877a423a991c0b10486205c108930d01a603341de8881074a003c020819703694c768d6834b04bd423e20885bd24b24c74117908ea63b4d54987c95d20b14c36058806b04fe09ec5da918d232e25745b085e8919f11244674757804e101492b87571e4d4c0636385ee8d331a6416e52ef80424e22973c02127c92fae5f591c2a5833f0c45082dc938b05cc37784fe8e1b1c341768e2e8087010c5e849b3938a26ca95acbd1252f0aa423393e6833f10442ba8543033e2f42946ca17204d49c61ab920ea4d33a7c71149c7976a453a4e2c9c50e02271a928cdd9253235c2923c3bd20b120ee1fb883b084148fe8f08c4489c3115427044e587f63c743e784e524d548be0948006a43b056428591cea42b0304488520b9f7e37f2453c489024e229a903c451099548161ad8ffaa3974d2c71951219c3e39dc61c8e789d9f3b1c76d8c391d9d443e01183fb214e4d9439c50f982da433a866c6450cf125566ec8e89024e25549104f7da7ce0aba798c12b26e13c7e0ac94b09dbf04a4244844924393a5e20885bd24b2094c0b684630aea1804867850500220f3482786c71bf539ee78f8cc69c533e243034e058532119a6f8c3f707f636226cec27d028603ec9284ba186e608445d086c10362029c10b85bd116e1b044df8335065a1b849ab4beb8fae1f945f54d97a6be43325d9d1e11a91264e07582ae912f3dc405b801c90831b04a5f47e1842e4d8a31ec5e50d163e3a312c705131112be1f581450bce30f4887439782024d4c0978f7b02ce1892041c083013a020c121881700320e342de8211072e1f8465d8069046210648d6859d095e0fac9c2884111ce43d22cec63d0b391f8600c8083072e2c7c1088243102e0e342de87e1095e34741d983eb26e64e1487a928b1a46155c2af86b30cd22fa444b8ae10ece334409a8a448fc300640418397042216f42ad90c5100e0fac97f8d190f6246c40518c24872f020c00c85bd072e4dcc25787e1010616f41cb9373095e07d41088a49269e0c8412f855b100e2e8488d93ad22291f862de8587218a1f841f5859c872f0e5c00c8e2901050e5e5d980830b7a264c25783eb072e43d43d89292976700647118083132612bc1f590f5251615145d98497026a52aa5d9c0190e82455c3d881250f7a41ac6f84993810608441c685bd0ab6431452481f5100e0fac05183b5222a3fb42d748838d1243021cbc401072d1f860e08cba8ecf00645468d1a8107020c7f09453095d09ce0948cd08107020c4c9413981323392041c7670032356c1398f4b010604e400c88830406081471186cb00463d043f087b0910709cc00c8882951b00bc7be4883951a49fa139c7671e96020c09c83eb00320e342de841515c2501c96485231c4608144418bb3092200641c6927f07661d2c70288971a0e09ca5d9c0130b7a156c0fd83110372446c18f8f9b24963672441d4070b7a0fac9648e2315c2148c9c28e4906c2220c0bf818706fa3c5463982991f711d9e047808284e7365c3348d9c82170fac5ba84950622155c2af94da810700643b38c6500520e342de80831cf612bc25283eb076e09cc5d98203270a387c334889715c239e498d87c72242042a44bc8971171042e3df87c70f661d2408587409767006493f8fb70e96110c3de8c95263639e2041ce9707d600643b38c650b0e) (ReplayFast.packedGroup 6 0x30413f827b017e032c062895d0c9203aa483c5e70bd20f4400a40eb882216f492c94510156062403490e5136200548c084610bd2118c31983bd0d5a3ba45508a9108fe241a060c185023610442de92590eee294c0608fe901d64a92060c5bd0822061408d80e1025e0b6c92c877711e62594060897094a70a5c0cd80ff037125c622184110b7a49640c280ab030e0624034803f21ca00743c386010e62294c0d085eb290a25c2529c7870c0200fc16991811af20ef4326924d15ba39824b8c7310bd21a744b88e231c26392445d8999840a33924b8c73112e226641748a3d05de295a4ccc9dd13ca0b9c4f649719c1e389c7178beb117625a67fb8d0292cb03840978185023610442de92590eee0344952800d0b7a10440c280ff058e0b6ca2880ab031243944d889650c0a1cc478589691c46384c724896b86c229ba4b4c1890e6225a45208a5d05ce29ba4b4ce2f0a364d524b2c6010f0d046e14f811a85f7538c11b860a85d30bec1748a3691f70b5471148f382f203823cacecf1a3919f696f8a5305ce29a216ac9711c4d09ce39986e121dd046e149879481d73fa48b38a7e81c310442de925928a20384134827f01d60d4c139811b0166030c05d86330cfa1bb43058349069a0654324876d12d2076c0d6805d11e614cc26989f914de29744cc88fb06020b52479c8f312d611fc4b24969802210447ce91b3073614cc8c98dfa8237038413484110b7a4964139803901d60d4c13d827f030a514408d83230c92040402f80cf0886114c21b888312d2520c3fe80fd140f0fdc1a981950a0e14cc21086e70e5a1f5c34e87b317d641c46734969924a25564aa88471a3925564238d2f2632349a4a6ce8319f625546b84323834606b400e83d10bd509ce07585bd08220d4c9c38185015503ae070827b04fe09a420885bd24b2514407580af01660abc31993e729c61bac3da40eb81c209a420885bd24b209ec0c2832301d604044ae8397011e192413f80cf08863d5c63e93e7118a40bc11b815502da05fc0c091ad0db21bd4399869d04e6520c07e883b97d6143c933883b0fae122c3d9907119a509ce49289791c86143c7fe40fd84e6388a075c27b04d2257413f81a3272e06b407e939d0bd60f4405780eb1af10e9e15783bd0c810c8e0c280e104d209ec05581f1882216f492c81f1015e0abc8c0857b0c1107c603490951fe24c8a07fc85706460802070c185074e038450384110f3e25a2070c185082216f492c80e101fe215c1d38e2328a2172459f87771826539c06680d504e6003400b80b314fe0b6c0dd894d03e21794326868b0c6503fe20885bd24b24e940dc87771f79038607f81eb03ee32a430b803901c103fe9d281b9002e066c066902901fd25a60de91670372080c9de83bd088629fc9268fb71a390e9e20885bd030a0e9c1a98969140f040406680170372017450347fd86de1ff41a591ac940f040406a94e7182600e420885bd1f3a172482c94611eae4cfc1d092c10bce1bbc1e6860b23e20d2456e8e2f13b607c24b4c295054608048b389910155220e20883530dde4cea1a9c35706a6182a1d3c5c9065610442de9259074e06ec00b819b268d0e9e2e4832b082216f492c81850eee304c06680d505b6003400b80af016606e49cb8a7f129a220c0559013140e0ef41d390590c024cfc4b48add15cf276c7174a078822260486e89b09107104453f8882929b496412d837920120c8e78b83229107172419584110b7a49640c29451015605fc0c0808902e246b445487331106520c4b8894d13b7276c8838d2c93b704ac0928e0092e31ccc717894d8a26531a454c64d1f09220e399947d1c5e07c64ac894d128a253c342894281c302bc57380fd01c203c20c2c411042207c40c290511f1a276a427c3bd182106160f880a3030a10442de92590486205c10890390eee09fc13d895d1106032c4278243102e10442de925904f62574108809521ea0f444b881a3077a192492683589107090c40b84110b7a49640f8827b12ba1ddc1089039014602540c28e2328a24c340678a7f04e6220c4368b609107090c40b84110b7a496413d895d042240e487a83d1003a068c492835884e737bc1398d1886b3070468e41f1830a388c208821103e208bc1b691ad0dce3f0c37686ef124e060c0c483591f263ba418443598bd20cdc50341f18146084420885bd24b20d642af81f08eef2b5444141f1a37a090c40b9039030e05e40c1908f01a207c40cb895d1af10d6610884110b7a496405191bd0486205c81c85e9243206f40f4819720ba281c32681791af1046e5da811a830b10442de92590486205c10880a306b2157c3bb8185017e032c0d880c504f641444ae884f96c20ef433c88b9109e11fc45441858eee0d642af84110b7a49641218817042251440c28295045e3e7482891ad030606240d286e70dda19d49308f9301664bf4068801d07620e7c48241858eee0d6405184110b7a496412188170422514481c936506ee06144ae9362a6cb08441218817082216f492c877720720d642af80a328a2423c0f881e912ba41749b1c0d11eae4d5e1d889b0a11f090c40b841104be06d40bc8183001e328c53f82d3276635e663e80f094ff51844d8478f88ba49823bbc359082216f492c8243102e08449ab81ab036209ec828895d2072007497e878f14fe))) (q (ReplayFast.packedGroup 6 0x306a2680c084670ba453741f193d2276417389e2830b104401c8337215e007444f914e818b43dc30240c1818a07c40608185046600e40d58561082209a413d81b30b7a4bcc450837d1286023c49b4233818a03042af8161831a03ae0c38aa8818b03ac0f880c10362192401c81ab0ac210440d98545030a16f445082330d3a1e440628123017e032c02f801d031224447cd885907360bf430288ad0dca20ec71f8161119d20ee28791571ffd1e4606081f1007203ac2de84110356158445082330bbe1e447c9868b1eae00448224791818207c401c80eb036216f4208833704d206ac2b088a104661a74324827b0abe061435692610166007403481011302033c02f844318fa4f9c42580fd2906281c3c8823702aa46b436c883a846709ec0d9826908220cdc2de9211209e0f445b080b3015e498442e869b0f6a1bb47be40eb8466251c0608185082204bc0c480eb129e177c9af8f930b461a2c7cd88ad1111253e20880c10b7a22841ad8e231c5e3d3c28d94c681d707c40808233082200e419b80c10b9203ac356894f24e649824a7c0390abe02cc068843718fa17641d2801300ba06d2075c947031204bc0f881010466048c2088039066e03040c2921106be1cbc803880f0dc20d6c93080b301a2110c0754233928e048c20881f100720cdc06081850b7a06a42f185e10ac2228408081790312253c7a7895310ba2c542af9451082216f46fd83e1046649824a9c8c311f5253e2af835f0e5e1ccc37086790526498405980d1003a110c075889185fe22424a3c0c103e2157c0808aa8928b104401c833700d642bc49f48dfa71a210e06983bd019a19047b581b5001e4c72119c45d09f907c60f88187046518ae05f938c85ab3f0c17d4233830a02ac01f806903e2030411980bf16c108ce2de8411030a02ac0f8812f114208cc406803f00d2060c060862b06b60b52315c4110b7a49642af94510bbe176476b868b18ee4d5c06842d59c4616f42088185015607c409788a10466203446f818303124964060862b108603440da80b301fe0b3c930885d05a918ae06085bd0822061405581f1025e2284119880d007e048c92c945108864d5c42e80ea846707c40c381f1018210442de92590b921514101893b0bc617840d981a9035e06140558189030601a401f90e511be2dd4487801d046631dc057862b0d260b4c3979454928716f420892f324b2484482783d104f616f44ae837d16c202cc8b192608eef1e7c16380fe83e316f40c280ab11be104492c80c10abe2cfc0f8877704f62aa246cce2f2902236456389418dfa2b2a49fc06b138d24ee1958b1d0e762be216cd2c10d2a0b64a71862a926f1c7417d42f38f6a4162137c67d02f7295c51e82f3150d0486399872b02f63f0c090937d04de402249ac72f0e661b9c8414391872229ec1738a4a9267448467a40eb9c4625a4075492b8b7a496435c86ad176a4b049cf492982ca378c08c849f0d1a09bc83a92a286133ba4184491f925224dc122891e9253091c49f870b1281248e28c85131a4a23ce8538d9e9183230452f8a3305f2290a46fc41106a64e1a450cfc311420b6a342c935125224cc342892a91b3520456448d3a90225e2404c96d1012256a460c96d12a60bcc4a342ed92b2250c4a782ed1289216646088d908fe216215ec92312fa25ec4bf8977057a24ea186c0c3251d0c0e1818ae713de0c341808a7291873ba451a48ad91fa33c2184c6a90611222e011888a912751fc4c6898f1315217624d93c2901701ac058909523c91aa650a9265159a1c0453e43378cca1aa2184c3091c5d0c8e2088dff11550bfe45282e7112506fe7118deb1a0903863b690ef0e59030606084110b7a06fc01c8f9d01c204040c482ff017e032c191805f0c9243da17fc0e1018200e42de8411037e0d4c0c482a505fe017482c8337086a119c99f86ef290a179a3fed3151482230c52e4337818200e417f805d20b203840c28411037e062414a87fd020203443da86ef155619ec54f8a9308f62ac217fc0e1030a030401c85bd082206fc0c482950ffa04047ce812300be06f4952839b0406110c7ab8abf138a4b04075880b1dd20cdc51a41bf818200e40708123082216f492c818528a2172417f826904fe09ec05f80cb018a0c8c483805f0c92023c0bc81890f2215eca7189c90d1206fc319916f12a91e4601c841124b22f441cd88c4837f17cc0df90950af6237c31f882b10ba11f446942ff91e610442de92590182023c08080e1030a061c17f88ad0f224e5c30b93668f234e940dc92a5033608dc15791a727350bfe0708189030e10442de92590182023c0808039030a514417f81eb00ba08dc82c91ad28661ed49cb80d10f2211847ab82730de90bfe0708189030e23cc20885bd24b20304047812f05b6040401c8123030a4e9402f81bd03724a9410180170336110c075823717a246b41cd88c505a63fb451a896505fe211c7ff931919ed25a67078e27263225a24b2c96505ff0bfc53489ad05ce2a1a4d6ca3f135e092450d42ff85fe0bcc1768a3c85ff26b417f8a56935b28c44d68249143128d651a93f314c928d651a82ff05e6295251aca3505da28ea4b8ca5115b20bcc533496599ea3efc73b40eb9c46389c1fb93190eaa340a060c4110b7a06140608353270e02aa060c1850236038420885bd24b2) (q (ReplayFast.packedGroup 6 0x45c01c83370182514406d81050d8a1acc3198187031a30f2082c0c101b60fac08282f3830e064c26641058182104408b8039066e036ca288be9030e064c90340db8822045c01c83370182041436294510d6618cc179801101b517be14b8bd0820b030408282f307c24752082c0c107d616f42f3855f05e604140608fbb082216f433985ef0366228447488911c5d17be06085cb87d64842179c117082200e419b80c107d616f4a289103203a12542499261062217bc5f485cb11d6017417945cb892a00e419b849324c2172c13f84510ca9172e24a8039066e124c93088230cf64c7c0dc8297052a28e2278d4b9280e0df208dd2f305f5045e08b80c107d643d408d8117110603042de84f107d643d42e586c50bcd172e10c80c107d651442e548838182210e2de83eb0bd5172e5f483ad96ea02aa08bc1170abe151406094510b9213c42e58843075a2fa2421c0c107d6227c8ff45cb818213c41de83eb28a210442de82432516205c45a910289e310442de9258875b2e5440b8b111275045e06085bd042e0eb2082c0c102961b2ca6540c1822e03040828652874f27f447f4277934e269437e89a2830b10ec4884105a8a2045c2af8277128a030410b85cb0106172408283a7030a0dac35484f106562e6c5f18b6717fa145c70644f1882200e419b85bd031a118c9cb901d02da004486741858146085c2088039066e061444184f104d63782278c1eb082200e419b808f0b7a118c80e801110861ad4930845d126e231427882fa830b104401c833728a2157c4a28217110606942de85ed0d6a06141f090e705c63782441c2170b7a4f4c231901d1083004c95d46a9831a2a521d3c0c1042e09dc2e58533074d13be2088039066e1904868805e874f030410b82770b96045c77485bd0bda1ad41d381a511aa06121d3c0c10526045a191c7ab1bc104167a7810484ef045c01c80c107a20f342ef9007074e0c8c2af821728a216f44208f4f020a064c13b81b103120cd213bc41100720cdc0c4818f03020cd4198805f26762d847bf888309de02dc7be410583ee09dc1b881048647045c1d380c10072401c1e683d108220cdc42080a321ce0c8c7a786eb24c211749f384fd21a21aa40b69397055e0dc416946c7958e250456443a78182045c1e8803908220a4c47787b500ba0e92149c1011529098e53d8a050496270a082c10505a5045e14980c1022e098c1de8641074d0f2e2de92590bd21b1c79243a78402424a149c0c1022e098c14b87e11ed646aa08bc263022e03041498b7f119d0a4e1e58263022e030420885bd0bbe0a4c92c88df25e6250c1d3893e92870dc406048df882216f492c80c104c60a4c2ef83cd0796045c46f83a7126e24fe4ae89b0926f0d4c3778504874f10442de925909de11741d3860b24c20d3442e48df8182177c10b82770e110f2e06082170b7a0f2c2f580c116fe03041e58263022e233e14984110b7a496448780aa88c712644b743a788c60e9a41dc8231eb606f21e5c0c10796098c149811720360f3410b9451082217a436386b50c6611749f384fd138a05b41578277243226c2354c2770356264a1e5c0c104c60a4c08b901b079a104419186ef0dd6498422e93e709fa05b415783710182045c131829306461bbc80d86eb24c211749f38411079a13f40b682af04ee48c42ef821727d10c8e1e684110b7a538ca42860b21aa3eca131c1170182514420885bd0486205c92c8263191e43d4930855f08ba37ec00589b084c7045c1218817082216f492c80c1042e514419185e904c61b1c35a863308ba464c1de930e8647045c19180c10bbe090c40b821708220f2c8d68d4d03620b9a1e5c373082216f492c8217045e06240c783351d2e09dc9d943238182045c20885bd24b2090c40b94510646323c87a92610abe11746fd800b248d0c8e06081170486205c1e684110b7a496410b9451064617a413186c70d6a18cc22e93e709fa271483343238bbe398a08bc6a90646030410b81170b9610442de8293079617bc35a8321292a20ec0de43cb81821aa41498323042e045c2e59451082216f42af88cf0d6a0c84a4a92590eee06d43028633001e004c1e589b0919f030408b8843842e484241dc2c70f211aa619180c1042e045c2e584110b7a323ca4a93408647045c06082170b7a17ac35480c1042e045c191855f119e20ec35a84a3087e09f40a18842919f045c35485bd203a227e5ba806701550c8e060821728a216f4035914f0646127c2508293176a49849804293842e09b4149829f04024aea41dc0c1042e09f4384c14306691aa60608217022e172c2999451082216f492c8243102e045c87a855f127e4a2c0608c8f042e172c35481230e12182c11782e31afd1c2610b920f0f563ec482846a9882216f492c8243102e045c87a80c1191e498410b85cb016629840a18ad51dd2259a32bc8231f8a06f21a8c9ef0d52195c1a88a8b049649943848a8e8f231e7c42b82011e2e072c3074695842e0cd419681bd10ae0b34099879f05c618a4947435186a2143428c8e7886a33a042898e76868f3ba4a6342e98c921cb2173c373065a0d4434a83731b2d045e0608143022e030413e821708221b1c2ef931314b2005c4214117882216f492c80c104fa085c08b85e9066a157c173877711bd0b9e060821704fa0cd419983472379) (ReplayFast.packedGroup 6 0x3432007c4710b1a003c04180c1042e080c3c8893f0666202437e8193030e05fc0c6894704ee0d2c18f825b133509de4498277067e251466a8cb902b2333a4a3c82324de191c06a46fd8106030410182170f222024199839306c21bf43d58947298e062417cca8712be0be452b43939cd20e4c6794947904614cc51a46fd8106030410186fd0f21251609587011d41248e95180cc9013388c68087019be22ce237ec5bd0bce2b741e4860505f6538c2c082950c3619d2329ca0b13d61c04504458d801e17a2199c9232902342c7518c391d410bde4d58a1e8567194c3aa403785ee3882007c55708e2030404185bd001e00dc10182170366178c199806908321ea415943338a8a04143c8893f0f5600d41b0817b030e05fc55381931f9e2ebc08e947d12e23e2407e8923204a1634562417b86c205ea01bc1c9011e030400787ab0cc2072401b8187069606341998637876618da181cf8906050cce0d883330ef518de927805f057e425a01bc0c1076600da17bc2f71c2100de04180c10a8a003c3d5847103920cb40d892110aae4b8c01b8637060716f41e48bd085ef081467141d3887e18ca0d5ceab1a2e443c6c840eb937e181c20c8236801f03041d9800e806b39a4679910f1ad1003e060847101063d3c0078203042e06bc3c8893f15ba2ebc0ec400f88e203040e48f4f0abe1514041800f036201640758709020a1d5418586fd03122022007c0830182151423886a903923d3c2af8557001e06ac0c3817f0326063415f82b12366017c927824d006a074c1b582f70eaa03f4a41851306a106ae04180c10a8a11c435481c91e9e157c2ab81ab020a1d5418186fd176a06040c4818f1e651d5668b88fd0ea906ae0e48f4f001e06ac95d400f836a003c02f818d03060cd418446f58b7a0f244df41c98392514c1f585bd0dea179a4a1cea51a2205dc75b48cfa2ce23fa3c8ceab1a2e05dc75e46f58182072423880830156157c2ab83eb16ea2e245f441c981820eec0e446959a1e144c68541c98d2a233c2de81c90f26030404186f5069617a4101821704b6250c3aa46f58d2a16f40e487930326233c06080830dea080c10b87551dd20d4237ac69508e216f40e4879302fe02ac37a8f63037a426415f899106f91bd60c691aa8d2b233c2de81c90f26030423880830d2a1e4410182170eaa1bd40d68943a49a24fe6888eaf1d6e30e474a46f58b7a1e4c0558419018224fc01e808722ce1e7c37a8627265124fe10b82030f5602ac20c80c1010623fc46fd4e111f51e460e485e88d2b11c42de81c90f2602ac20c88cf0182020c34a88df0f2224fc10187550a661bf24a0cfb71a011e461608790927f01a40608083222e4264a3c9421291238da46fc27d0d2b11c42de81c90f2602ac46780c101061a5446f820311221d5437e8189118224ee7118d0102ee389a3aaceab1d6a345c75e87551c5d23fe055818923f2230410e88c491bf1a5446783098a660c2234ac4710b7a07243c980ab0832233c0608083042e0cd40de812303121e4434a86fd08863aac75a93191d79233e06083bb1ebe11c40e488cf0b7a1e4c05584190182237c30c861b0f521bd246fc8df0b7a1e4c055820310461eac97c84190182020c33a8297052a1bd431385810c120874a7088c491bf208c32b81bd0c321e7c37a475582560fdc3aa48cf88e2072444f48c59d2a34047078f4d18e1227e2de87930156106432f80c10c0a538c30585811fd208d42a84891883216f42f4860529c6085c2c08627258107260e483ef0432484237ec0bd06a249945384351954a2a8c37e8aa086070c0c0c4835090bb3aac75a8c8514ea3af2354cb1b179e2f4c06d8bd48393020c06084710a8a220c0e483b70b7a02ac034841911ce26fc15985e310ba1ddc0ec86a9175d220e7528c7f1d5e29d475b485d818216f405389bf0f56020c1db85451bc219bea7081048cab0624482432d865a0d6c08241c988e216f40e483ef043217b20e4c0c11f1616f432a85e3039202aa32ac55f24de208c0608545010616f405389bf0f561952238c0a308e11956129865488e3084405380c10b7a17a44df88e70dea18a494583eb076e14cc7a78f571dd211945488aa108e22a5a32ac32d02091186077846c84e707046884253904649bc1ad41059c4634047498e2701b7008c93c40c18b92030406d9273082215bca6e86890b7a3e7492c855b28a2041412986e51b0616ac88d864322ce52943194105882216f42b78f9d29ba49642ad911f28a2483c38d936b0e3a4eb413981f91b061184a7540db818216f42ad8fe10b92236c2f383eb01b60cac58e926917c5036e06085bd0ab6179c1e884110ade53747ce925928a2036c12986e50dd6360c2d5911b2546459c1d4845d212a19ba06dc0c10b7a156c2f383d1149210442b794dd22f23e7492c945101b61b840828bd1022f4f9c3da9094820b15bc208803f03da0ea43da88eb0b5619c433682af08c218ca06dc4110ade3e7437a86290c324ad4208856f1f3a00fc0f683a913c21ed414c88eb256503062e492730182036c5b98117020a104435986c50022124401c833728a218cc227916c820b172493980c107d6036c5b980130022045c7dd94510b7a4b24a0382db10ba124429184c71fca501c2088039066e060c0bc90f91e2a4e5c55b83b10371036e2e492730822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a410b84708b1b08442f445218a42003c06086f50dd6198493084150066021c37783eb079a0eec7af80830b1a0a5c1b881d908e116360b8841522d2064ca0d91808a43030400784150066021c37a86eb0cc2178c2ab83ef079a0eec04181ab05ce08b46a6818702fe063427e83b101d2033a0bac06916e60304041854502e906ae00785570abe10f405540878b7a1ddc108825503d244942f44033801e105406085bd00661b94397872d137e538c30285210c92160430d8ad3122a244c952403d835618ca019c5bd010e00f4007841524b2179c2f483d10b1a00cc9c189210182021c01e83b30bd2085c2de85e707d6030404187208b1b020c06085bd010e179c2f4800f082a00f492c83d107d6085c2c686ef07661e4a3fbceab1b22429c68b479390c61c86329924d08e116362f482110b7a179c1e684150182538c30282fb0b020a9449b862d208d021e06083b3010e023c01e44998abe155c00784150182020c2de83e520ae12642c68462887b16f403383ef1bf50c0e12f822d05cf3d3c0fbc1d904e5021e00784150b7a496406089bf0dd64984473803d0356026404341ab83ee07ac9cb8f731ee2434422f80b701e1021e04180c1007a003c20a85bd24b2118c04385e307ca06ac7a788e8810f10542de9259014626fc375926108c6239c908830307a209ec7b8924f16c2063c0be843d09f900f606083bb0b7a021c3c9800f007a01a45b980c1082a020c2f385e9079a080c108821708e20b9c0ed879f10ae06b407f8a53059e20942c0862d0c4e0b742e58601278e0094a708c710fee34022e5c171165d0b9e04180c100d22dcc2f4821708e2493441182e688e33afc74a8eaf0d4a2aca173c083018216f43c985e9042205c410b82030bce0f348b38f13043a231417382170422080c2de87930182105404190d51122233a0bac90f15ea2f3c0ba8bdf004214644004087801e00f406084150b7a49644df86eb24c211c41ed860900d2021c05988ee88e300f42de855700d2003c2af8dfb07de178c04a841524b203044df86eb24c2118c473808302e2172c06085bd11ce496413d806908e245a22e5d38d1fc60b8c97c866e807b03041dd85bd0b96003c20a85bd007a03040d783db242218241f78257015500f62de803d0b971e4c08585e8807b00f410c810b842202aa01ecf4f24220fbc0608083015609cc12f822d03b1003e06083b3001d00d68b392a303724bb40cd8bd0801f1c8400785bd006a042c2f383c925e649641e8803d10c6172a390c03d011e030400785bd0216179c1e4889f07661c8247fd4212305227e14a86e70f521cb430d86788e43020c0608035042208641018217001e16f408585e712760f2492c83d1007a0b54390886383ee3dc44904721913e218c390489f8e6649342838ea51a22220e6f88fd690c70b14404c101249d1c869d1818311810d26151834b069238a2085c00f006a00f40d7810b01820ecc2e5c0c10106172c4de8bd68b970de41b78808821703041d9810a886f5244220410b8106030401a8219001e080c10b893b0366157c08582e70e5d042e2978189031e2aa201ec035042e084410c8203001e030404185bd007a06bc3cf81ad0bce0f243bb80ff12760b3c39687331f8603041db8189118100f60608035042e084410c8203001e020c01e810b076e24ec05585bd0bce0f24979925924be0de40c3817f22d2021c8c081c9a57a0b6c46080af120d042e01e80c1006a084410c800f010616f42a285570abe178c1db80ab00d210640858b7524b226fc4418693176a128c21f8721182207440ec403d810603040078035043200f41db831104060724324924d075b34447df8eae8393459c06085bd0bce0edc1e4821704220864101808303921cb43998fc311fd072604180c10406086410b893b076e0724173cfc329c10726108889e807b00d410882190156106406083b7006a178c0d48545001e218c1088219010616f44df86e124c20eb4249843f0392220c05594910e3e00f40ec41c9801e218c06085bd137e1b849308035036606a41088219086e10fc0559491007600f449a80d0806b003c06085bd0bd24844053925911ce00d42e582e707a21bd43709261011e0de40e48302912f02cc5b042e7801e17a490883d10b7a029c92c80c111ce1bd437092610b961a5401a83ef0a8a4e14041808f0dfa0c0c1738733076607640c78297249d0c0e95b83029013063492746fd9d4a344475780db1d6d1a560fb81a5112e4e5a0a7cd0f1a16343465c814f199d172e01a80c124220fbc04183b70b9619be01b89f88b97535c00744718156021c4db918085cf0b140e4c0b31ee22d8201ac0a30182003c2f492110dea00d47e1808307de0dec1db8545270a19ba01ac083018216f4007921107de0254139837b076e029c2f486f511ce2e841738b49045a19240ec400f801e514c01a808f03910d4673485131cd900d604180c108e2172c1018217101216f400783eb1c7a00d40e48193030e0bcc9b083d5092a124c55388ab24c20d4434a86531126049428d8de486a30ecc7af83508ca7208c1d98f5b1eaa4e8a01ac471001e0fac2de80830182172c2f3821704060fac0d980350f223d3c56e87ab02f638822e5c5cb001d16365a18b1b221e2f3a007c1c90132003a17bc65305ee26ca007c1c9011e003a13bcea10e02) (ReplayFast.packedGroup 6 0xdf20bac0bd010603042e48033001e014c02b80ab1c7a1a7c1188203042e2ebc49f89c913361604075c6271f1d02f604180c10b9200cc007805300ae02ac2a283490d5202f416386950d6a0df205ec5c901060304019800f00a60d2402b85450d5217840ba80aa80af028c10880530b92020c0608033001e16f41db827300ae201c07592f304aa4d6202bc0530b92020c0608033001e0d24907805701770f6c12a860680af03042de85c9010600cc00780530692483c4df83d90abe09cc1db82110d3e076460883730552066c0eb822d25da1b440da8d4d017618a4186405380a6015c7d64053817a03040298b73076622d2029c1cd011e073415980bd082a172404180c10066003c2de833303d6014c10b8bd101d33eac30d86270da1014e02b80c10566073419981eb037602f40d185bd0bd60f4420a9259010603042e4803300a600740749193294d0cce2e48083018200cc0078057017a105415981cd066608c410187f7006a002c7cd83b3298900d610b85bd0c7a00d2199c5bd1f463e1c14a87e11fda0bea0e6c2b3010603041db80ab1c6e172404180c10066003c02b80bd066610542de9259249a209442b879f039a3eac1b2862d0c36189c36882172372486420a93c70c02172a199c8231f463e1c32187e1037a1b442f28bfa8567015c04180c104220acc04881f3261606f42a08823139209ca159c09501820edc10880570b92020c019800f04e603ac7c388251f56186c31385a70da103ae0de8823249902f61598219207a015c159915102460fbc87a85c901060304019800f01d61a7419980bd01320aca05ed0411f0e1e7c90780bc86673aac75e84b51d6902f61db858d01790ace2e48083018200cc00780eb00ae16f415983eb21ea0ccc0348419098238f40478f87076e1e7c90781e88667015c15983eb21ea172404180c10066003c36580eb0666080c3c8893b01560d44283839286a3080c3c881ad0722193c1a843918f223e1c99887210f560e42199c05710860ace2e48083018200cc00780eb00ae1bf41598203042e17943c8893f0666023c4ef43338f2224ec19980ab07270e4c327c36100ba29ba159c2b3011e172404180c10066003c37e8e3d01d63e1c3cf920f0a660edc7fa80bd954229ac38280bc85671bf407580570b92020c0608033001e16f440380ab03d606ec159864f0da2189c34485810c090ace075808301821724019800f00ae1bf435a82b70a6602ac7c382b31dd21c86998927100b206520ddc8070b7a06ec2a08bd08dfb030407581f3076e1bd62998ee9153d163671e8521810e38c2075c0570b7a07dc075443d8da214cc7748689266107de1f7944681d7015c04180c103ee03ac04783b7249a38da075c1f701d6015c0608083015608c410182170f2224ec17386f506c22a0c542858f13690b9e7528eb71a2237c465242318b7a201c2f5911721320f44a4792ed17a107de2e48083018200cc984800e81d7015c10890f504be06f41f782311046026a02bc5c901060304019800f0b7a155c2af85df00ae10546fd806901d60f6c30481cb17a207cc1db88b481d7172404180c10066003c2f085bd0bbe155c2af80571bf6004c0da8823082a26fc3758069087a026c42086d1006e148c7cd87f681370304041825f014608b41db81f680af030407583db036217240418033001e0b9c2ef8499013617842a2809900ae163435985210d2a1bf402e86368dfb1eac1a686068c6f00dc0f8893a83d302f40f493308a432ec45e286371635015e04180c10b9200cc00782e7013203ac0d285450b7a1b2c35a86a90d2a239c1ec852100ae2982290c5c90066151435485208d2b16f4907869507b226fa34ac69524c11bd61a8839281d703041d980ea8c1f3e247a8458d8bc215140828755006e0ccc43d839281d716f406085c9010600cc007809b01d6163430782a303b21bd2307c58d0b7a03042e480830066003c04d80eb05ce183c37acebf1cde25ac74a4637840a2f6a307c9bd03b20a5c404458d810603042e48033001e026c2f082e7013216f407586cb0a8a1bf42d38c1085cf03042e480830066003c2ef849901360b9c3cf83db241e3e8430342e78b7a03042e480830066003c04d80eb0bbe0b9c24cc5bd08322dd45d289be85cf0edc2a282e7241e0a8c181c1d91c6d0b9e1db80ab22a241040a480bd10ba4d540f4c70714dd03ae7d18f8b052e0a5490780ea8137172404180c10066003c2f081e903e6097c11683b303e6024404d82e683d30c0c0f480c107b617240418033001e02542de8499054a0a9c473822f008a0f6430388ef0d1214860599260893303041ed920f08e3095c30343038106030404e8095076e1724019800f0bc20c0a119c23303e1021e28c85131d5900ce1958bca801f03042de800f082a00cc04386e525e626fc92f858d10660bea0d5cd011bbe049c74940878b7a021c0d585e6810f021c04781ab2516021c019800f082a16f404c84991156002c2af8557018216f401e83bb87664b6201ec41503d60f6c7d287a10c1e1bbc01e41ab810e023c0d580c1001e105401983d10b1a16f497985e9063e085c12d803483570f440438033001e030437a85e30cc21bbc37592610d2a05d60c68636810f16f404385e7010e4a2c00781750355021e29083eb01820eec0198f5f001e10540418087249a)) (q (ReplayFast.packedGroup 6 0x696007855b0b7a179c1e68415006a07ec2d58571010603047f091ad05f62b747d9882f1d56345c29e8d9082eb3ba429981752662531c02d8689241e10f486082a50c3a4a3a0baceab1106345a0a7c00f0ab6471c01a40ff81de003c2ad803503f6477c7f085c90106030401985bd01fe053c7f68fc30bce0f241e6911b254606e40cd8bd10b364e8c168818f0306434487386d7118605d20d1cead1bce001c6c3414f801e00d4077855b029e065e32181fb223619dc7e38297052a4e8c11b859b0c0d05d60d588d2829f003c077855b0b7a179c1e482fb052a003c01a81fb22362ea4651940481ff156c10b807711b503be0518035801e3f8401a80aa81c734047df8e9281bf0a9c11b888e817b206c9608f7502ce14da05dc2d511420a9416c409b816e45c203bd11b1e5207e40de40538b7a225201ac00f0ab63f842c385c90106030401985bd042243148bc934f03ea201c8dc83eb04be477c828822d076a51c488d82c50d820abc40d8a27006a05b441a4035806a014a02cc00f03ea08442ad880720a245e440d80830182161c7f085bd218a0fac02991172372324c01ac03500af06ac09580ba80a7070468640358382053a007c0530b92020c0608033001e00d436086bf0b7a01dc0fb80571cde3abc74a8e9d1a21015e04180c1006a1724019800f0d7e1b0402980570e52026c03b85bd03ee02ac38e86b900b23e940c68037234e061c06f80ef1551026e04780c1006a17240418033001e015c38e85bd0832538c3028581137e496441f80530eee154202cc0830182014c2de803503ee1724019800f00ae1c7434f86c10d7e08c410183190236061c0bf841509ae249405e893a80af00d407f8981010603042e48033001e00d436085bd00ee07dc02980370136038c35c86bf00ae0ecc4fc8189035a01645544057810603042e48033001e00d435f80530b7a01dc0fb86c1006e1a7449d805701fe038c04d8d950e621b9c9cb83b3116a20944fc85411f5617fc2f282b9187d03fe04d85c901060304019800f006a1ae448940ef8b7a06b40d185eb100e0f4417d87a906a618b423084d881c7026c02985c9010603040198035001e03bc4c080c1076e026c2de80530f3e17240418033006a038c20c80ff059a0b0400786c100ee07dc01b86ad258203bc35f869d127618dc2f28b7500ae0edc4128fab18264d22077c79f10ae1c641678fe91e2e072c303409b80ee026c07780350b7a172404180c10066003c36081f700a600dc35686b90d7e0eb44e485410aee06da077c0ef006a026c4c040ef8b92020c0608033001e014c01a807701c608c410185bd03ee026c36086bf0d3a24ec02b83b32499038e2de807703ee014c055409b80ee172404180c10066003c01a85bd0cbe1c6404d80770b92020c0608033001e00d438c80530d72038a074cf1d24fa3562071c6490cf206e414b82950a823d4206fcea30e02343a05ec94504ee02ee0948cce8137106441f94e30c0a15442c04077a89a03041d9808301821724019800f006a014c36085e10cdd014e04e803506f6025401a85bd0422014c40390f507a2020c060809b234e1b94302854126160edc139825700ed026e01a821100a6201c2e48083018200cc00786c10d7e1a7404d81f326161504a6e8fed1392015c74a409b806a16f41088053100e49642e48083018200cc00790f507a20edc1398077013620942a082570c161b9c38d819701be03bc482409b8b92020c0608033001e00d438c8257235901de88b909925da1b72029c035018216f442a80950146014a02bcea51d6e344475784870046142c0958a4680a7172404180c10066003c2a28211006a1b0435f83b700a606940d883db1236206c02b807707b21aa40828197124e037c077865480ef030402983db0b7a01da02bc0350182014c1ed85c9010600cc007871908e1014e04180c1076e151410885c90066003c01a86c10d7e097c11781050136206c3248232806b014c01a803d830e454201ac0c10b92020c019800f017600d40348b73007a014c04a86cb006e106434f85bd011e0edc02b89428177172404180c10066003c01a86cb07d6014c05d8b73002602f487a84f0817b172404180c10066003c1d980bc8177172404180c10066003c01a86cb00a60fac05d90f5175e1acca4a869f0b7a17ac10180e301d23e9412d8607054a3eac316846d076601640c9890481d31a7c1d9830281c71e445d783b71ec6076417340bb8b92020c0608033001e00d43598053292a1b2c1a480bb175e183a05dc5c901060304019800f006a1acc02994950b7a26fc1ec869f0176028c2e48033076e09cc4de81d91822498405981d0806b00d404785c901060304019800f006a01a4074817501c503a601a808f018217240418033001e00d401e80e380a6025420c869f0b7a0edc71b80578eee493201ec5df093100d602985c901060304019800f00ae038c0dd803d01d200f420a85bd25e608c418f8035002606e201ec4150b7a155c2af85e1137e05d492c86eb00263e4c190803d036906ee07180aa82eb16f42ab855f0bbe37ea071c0a300ae172404180c10066003c029869f076e09cc07180bd8b7a155c2af85df116a37ea02bc5c901060304019800f00a6015c05580bd02ea03a60f582c70376085ca18825b069603a430341bb8b7a06ec403832125e6) (q (ReplayFast.packedGroup 6 0x156c10b80768167001c047800f000e16f402c8a490406236c20c80c10b92020c019925922563f8405d8733076a038ca3881f9016502ee00780070b7a016441f8a490406236c7f5841901821724041803300d2496489581ed1fc2156c338866d076a038c157803b01661cbc57986e10c6602dc00a88eb118216b430090e48167001c06085c9010600cc00785bd0832496402c883f03da0abc01d855b0bce0f3446d818903910166003808f000e003c2de841901821724041803324b244ac1da86f4806b3aac68b8eb513ce3af2003c035001e156c2de800707d6401487690c500b2501c5b9837d002652e202cc0c10b92020c01980070b7a003c2ad83eb0bce1b143598feb218a17ac04d8633200a00d48768baf0466046c1ec805903f6096c1528045016623aa02cc5bd001e156c00383eb0bd6431401a90ed0bce08cc08d83d90182172404180330d8a1acc7f5809b0c662fa48028fe1040603a422180c706fa0c7c14c9167254611ac47f4007801e16f40038415006a4bcc04180c100b21724019855b02361b9405e837d058e0afc05d40bd8b7a105492c92f31fd6156c0ec821711b60f2c1e681a3037a48646c1845f016e05b427e819101e1001e05e803500b2003c7f0855b01be0304041824d072e001a126c00f1fc2016405542338696483a118c3b528e108be9f588a0845b0f54a2141ff8b0e0c5a0fec12f067d0486915812083ef3d3c41d41f38cc222a20ecc55b11a1075e33283b083a30b1c46e41cf86363eba0e6d4b3001d06ee2a98ed2834b3e5419d41a3857e0a0a0cbc55725f5062e2a9855882eb0fac881415180c652f20a7c3eb09e902062a5808082430544a4b411f8cb6162a07fc0630fa503be28a83be81bf16f410b88b70d6a201c05fd495023502f602c8035001e156c7f08083018216f446d8a490bce0f241e6811b25e649647e78fc3017a1c8c05f81fb0b5615c400380df2546048408f40df834e0ae455640bf806a16f402c800f0ab6179c1e4811b010603042e480331fc2236c1e692f324b23f0c05f8d83144e001a05fc00f00b203042ad803511b616f42f383c902363f3c5af40bd863e0df412d80bb8592061c4914059806a003c2ad85c901060304019821122f24d3c0fa88072372288c1908f8d23be51e49c080bb0da2016482e816d0d121414280933f031643fa05dc00f0ab608448bc88070e3a09648d64059801e00d48bc934f0642016204dc2ab01bd00d60078feb0ab63f842e48083018200cc2de803503f6477c05d83eb03fa0c4455d85e7006e1b143598be90c6602f45b980130372446c2d58571017e1bbc0748443013641ca05fc00f006a16f405d80bd082a07f4a0382fa817b020c060800f006a3f8405d81fd0b7a156c0fd91df1fd602f42d585710b9200cc1f585e70d8a1acc3198be9157600dc6718fb7088602fc063c2a508d6446205fc3eb0bce1b142e4803321a212ba05ec00f0ab616f41f585e7062207f40cb90d9229902ee007803503f616f407780bf0176105437282fb1302469c20a800f0ab6477c7f585c901060304019866d06be1c943568f350dd102ee04180c1001e00d47f080ef0ab602fc45b81fb23be3fac2e480330b7a02ec2d580bd0dc23f0c2ff80c70d7218cc003806b03fe2ed449580b907ca11042f290da800f053c01b800719c63efc750850f1d59031e00780350ab602fc45b80bd1f861b9c0fd80bb0b5615c407791df1fc2172404180c100661ccc92f8507018e03860a78006817b020c060814f001e156c01a81fb017616ac2b88fe101de02fc45b91df1fd6172401985bd0e5a1db439880e10d72141c05e80ff000e02e40b3824c829f37c475184051b0903fe0078fe10b92020c06080330b7a0bec1f983d5000e031e51391e4800f00dc671927f1fae1d2c7518d851bca03f400340bb801e156c01a81fb017e03bc8ef8feb0b92020c06080330b7a19c433680bb0b3603fc37386e10e3218cc2f383c907a2031c30440ff801e19b4338808301823f842ad88b7006e07ec8ef8feb0b9200cca6e860707920f541ec88770c66031c152846b2232110c074cfb719c5031e11b8f71055202cc0e740bb817e003c33686710ab600d40fd88b723be3fac2e48083018200cc2d68571029e0a94373846b01761ab431980e9176a02e42209197018e032c9d140e9810603040078fe119c6020c060800f1fc200d40fd80ef0ab602fc45b85c90066477c33885ad0ae2053c37380bb0e4a00dc34e85bd01fe0f542428353235a0874080927f0e96008c02f8195004a048c0d180e90702291a07fc0830182003c7f0803503f603bc2ad80bf116e172401991df0ce216b42b8814f0dce02ec01b8feb0cda1ab4319810101820a94235800f03f603fa0a7c1fb21a2493a05dc5bd001e03bc2ad80bf116e00d433885e7079202ec92f866d010603047f0803703f6477c7f585c900660bec34d82a50c6611ac0808ce301ff46cc9958440817f020c060800f1fc203bc2ad803503f6477c7f585c9006603fc2d785ab0ae2053c01b8175017e3e7c0d288a90d121bbc7c78a39037106967cf84150182003c2ad81fb0b5e16f417d82a500b6411c49b849b21823e3c95240bf810603040078fe101de00d40fd855b01fe16bc0a7803702ea16ac2b891df0b7a0694377803700aa016c6718fb708864a9481580bf120d) (ReplayFast.packedGroup 6 0x4148d78e22818700cc00780bb015607dc060cadd017b172471e91af1c9102ee2f480a3076e07dc00392c50a8a02d460881b10612438c196835b0032388a05ac27300320d62019c00f000e00cc1f791512082086404e92bf0bda061c09885e927d6157c11d808b15ba23ec70f835b03623ba4131408b8b46094c7178e0f29020bda019c00f0066022c05a80bb00b208445d78007047600e47af93d7017a096c0e882a5258e0e948938f0c817b064c46c8187008e3ba415e80bd072e276a05ec187032605fc049c1fd012502ee01980b50abe06cc0b040b58116001c0078033014e17a42af80390146061c0c68baf21c20ea43da8c7d019d022e08580a701160ef45684093912603f4a4185130d8d022e05580a700660ddc1b6895d077a0e943da836d06ee4bf4053817f030e4c8a019c00f0066197c3308add16ba2cdc6038c01181e38bc1fd812b0a16008c9b84033801e00cc0458093016a07ac0d08059000e00e402e92c7074a14fc2f383d1074102d600380b30a6600e40808397016a069c05d87b50186244205dd2d1120d02d62998953254a3d5c1704093800e00cc04580b30422003c0d485e30bb6155c2af81af036614cc4a98039047602d41ec801d0f6a040402f82d30afa024c05d834f242a065205dcf5905b502d601c80b500b602dc15190e107521ed463e80d0816f1a6416d806b07c902d601c92e281673d3c02c8f5b104600e40dc89b90ce619ec1d4861d1c09022e085803281131bdc37882950c3219d202cc3c9287d00ce0078007014e17a42ab855f0066016401c80891e1a3f140d883a910520c22044c6731dd214cca6382631c3d016605580338bd2157c0078007014600cc0ed8fc50362016456e90e306b6520429994c680b317a42a28e2f0616455c61790ad198d00ee5bb802122ae4d6c69f4033814617a42af8557000e097c983877900660a5433a8add109e293a019c0070bd2155c12f8779260e4bf42af904f001e00cc56e803b0aae2dc45738ad7149d00ee31590950481003e10b904f001e00ec310865f0cc202241f5814b099a01647c081910b6d02265bf82170bd215142e48e6301561aa48d78b9080b3085c2f483b3000e4b1419a8add0362304475f8ef91db650b46da403b96fe398c055803b06d6063402c9397010702bc530405980760dc45bf800f1cc602ac1b58f71077500ee10b85e9007606c4384405783120d1a029c14309ed00ee5bf8e63052602aa019cf790ce9003e5bf8217014e003c568833700720ef2007ce63000e003c10b85e90abe44ec1f18557014e02ac01c82931e1a52a4477400f9cc6085c2f683d10bd2155c0538007015600e41498f0d27fa23ba003c0830182003c2ad8feb0b9200cc003803500761b9403485bd0a5205c4419948508ad00ee00780c10b92020c01980070b7a00d40298feb083201a492c808f0076015c2f28dfb0c860ed402c947080af00ec00380350b7a003c029841901821724041803324b2015c02cc089015e360a02bc0c1001e001c2de8035011e156c2f383cd076a51c42d6911b22ce4f1c30090d5031e0624491403b800e023c00780c10b92020c019859d1fc200ec01b83b513f1014e20c823520f500ee00781d9079a156c7f580c10b92020c0198217000e10641e588db006a16f492c81ed011e05c41da807728e216a40fc803b0dde18043d6403b883246b4282823508be539201ac0c10b92020c019805900a61ab400785bd000e106492c8feb0d7218cc01a92f303da0de48048ff1007602dc0c3818d01e210d481540538b7a003c2ad805924be03042e480830066001c2ce88b7083200d4979925903da023c1bc90091fe200ec0c3819301164af416d80531f9e18041da85a880a7001c01d800f0ab6497c06085c9010600cc2ce8fe1116e00dc7f584190b7a4964895872b0d360ed4071866d118218cc05b8906806b001c04780c10b92020c01980b3006a1ae400785bd000e106492c8feb0d5a18cc2ad88b7107e44ac0298fed00ae17945ba843f0169015e7f681ed08323fac02b81f91b063fc401d808b076a3c3c2d440579fda07b420c911721324eb404590e502d640ba029c03501821724041803301661ae400785bd000e106492c8feb0d5a18cc41f94dd235a014c2f28b75087e10ec02b80b5846202260348d83007623aa02bc67129ca00ec04480fb01e1014e00780c10b92020c01980070b3a3f842ad8035116e00dc20c85bd01661ab496092592256014c39883b501c627a44f1818905d624b2029c00f000e106401a94dd0182172404180330b3a3f842ad88b7006e166c4fc4035800e023c05980070832003c2de80c10b92020c0199259225616747f0855b00a602ec01b8f9f006a015c344920f1f863e3c93b92190bca2dd48be84a280af0304041800f000e172401985bd083249648958521016601a47f5855b235a4cc411a80890312206c02b85e516ea1a2c2518929023202d46c14057800e02cc0078419235a08d440d8fe10182172404180330b3a16f492c912b0a424cc40c48089006e156c8dc8931023a520c02b8c4b01fa343400f94988177014c0038419001e16f406085c9010600cc92c912b042e0c8c1da853303d238f2029c0b3000e106400780530b7a03042e48083006601a492c912b0b3a3f84321859b017600dc368868b0bca27e205dc00f0166)))) (q (q (ReplayFast.packedGroup 6 0x22c0a28059020230f400786c50d961acc1f580071f3202d425e84b90302033c06a81cf002246cc019855b23be52bc89d8f108067001c7cc83b3006602cc87e82030bba0f941cc8197139218cc5f78b2902ee3022059c5e124c22e0c05991088117051402c8101187a003c36286b30cbe44ec930863327aa0ce488d808a816b4cc405a870f0e0e2b6a05ad33115121c0c54240b386020bd452b408b8cbe016400780070166156c03b81b90bba004c0ce808b220902ce3628672807b016401d800f000e00f418c8193030e05fc0c691350166020c05a805d1f3202f205acbaf000e02cc05a855b295e16ac49180eb0b0902d67748baf1f3e001c05a89231f1e189c2bf89c928ea25e205ac55f08a64e749474083831a061c13e8a9501060dac30b80d481671a7c8df80b2807b0164003800f1f320404043803d0167190c3688f290ce6446c0fc855b1eae4a92043c143042e1ad404391aa8117106c7e394ae80b300ec05540578266047201dc2110076156c0fa91df00ae4764108855b07d646e40a28c3d089e063c2644057801e00ec10881f50ab646e4051858700b2097c02b808b21f6326c72481c11a5a331c69a8c2f243a3372045c4ad007501660fa8a2306e63e7c0c6818708a643f202bc03b0422156c003800f1f3201dc01e403b8422003c003803b0d961b1402c80570cae022c1b680b2811708441f585eb0b7e201c3628657000e028c52780b51e1a02ea02bc00f0076016436286cb0d66001c02b836d0d3e028c52783bd0ef6155c1f5821103fe26f46a6818717d216249304057801e00ec04586cb00b238bc10880071f32028c02b8a4f018206c449384c302f20ef471787fd03e1030610880a3000e097c1de81fe80b3003c02c869f000e3e6405183bd017b2ac455a81930e062a7a02cc059001d02ee1de8824816b028c05d81b7077a4b2c05a408b8d961acc7ba881b026a125c1538a4480b3001c10880a300ae3e641de804f94de2ac43828ab48077013c02c800f0076022c34f836d0422001c059ca4f0ef62a6c4e4403b800e028c01d408b9c5e084400380a300ae3924527803b2372403c04581db016648243eb874d18c2326c4ed907d19e1022e0de80eb017500ee7248e2f0a8a3e4c347868d1936276c01d880100423182027c0590146003c0038e490116424c0ed80b324121f646308fcd009e03cc8d540b39a7e36ec65780232585022e35a854504220dcc051808b24121f647e68c61028609f46f08087050a097c0da834d218d022e69f8eff01b63bca02cc007001e3e6405980590a660844403869f06da0ddc1b9800711da09740bf8187037a445c7c781b70c424c8c4dc808a80b3003c059869f06e60c6410880071f3215142ab855f1f261a3402c819302fe061c08e80fd12a101661b98f9f0d3e0c647cc853306e622ec0bf81870146047402c8a63134225e408682f51c4a44c466440bb84be1de44e440b3801e001c7cc821100ae00f2043c27d1bc2033406a8c1305c610e4153926080b314645c594b716ed015e7c38ec51f4500f67748533266100ce4c2862512bd003e00780570165003e003800f0ab600f41f585e70d220f7c52491790432016446d80ab03f600cc05e808705e60d8456e8a8715121bfc53d8189031e446c49140879e96384201ec00f1492001c8bc82190406236c05d803d016602f43e6823b0326021c723885b1dd228a2043c019010e10940608ac88177003c52482190406236c8bc800700ae02cc05e87cd047602ec1b080c31c8e216c51040c386c200640438425150e03063eb86a50e9a49fc68640bd9c46006471040bb9c1e24cc00c8e6b19e630e47364057801e00f652491790432156c02c80ab00670ebc01c8b0703f6017ca38810726ba3c22007c03328a600f401983eb001e015c14d82f301270fac1ef8495092649842f34057807a00cc1f58211209e0bca01ec057016600f402b800f1c5e00cc05580930406029e7248cf102ee429c6d7409380720fac05385e90bda0cdc2af83e3012644ec44b835a816738f400c8e4880af00f4019800f00ae0fac0038add257e1a442f381af0366080c378869321c64c1c0a284cd0a0e02cc33e82f88167383c0df8669150a27341248a2c80af00f402b8f4f0ca602aa02bc007007a02cc055403d80660fac00780070422028c95f85ed007a0edc02b8e2f29c2024e2e082dd069e4a6c9f5405783ee2b7201ec03307d608442f685e9000e4afc82780a70146003c0fb8add1c5e0ef401e825f03fe293a01ed35103620e8c92a835b231204d49f5403380ae00f402b8033001e02ec0c980ab02fe061c7af800727ae024c05e40bb800e015c01982110bd2157c962926f0117097405183b7182202d202bc033001e001c02b83ef22a2410404c8219013a4afc2f681310bd21704170855f04760edc04588de80af015c1088033001e001c06086f70d221bc415182950c321a4c2c186750156080c003841b0b9202f447483e50bc602ec4e4805d104902ee05d893f235e1e52060c057042202ac01980c100ae084405580331e9e194a05dce23003224ea02bc033001e02ec05581f70bd2151400385c9018e015c0d8835b231e030202bc033001e02ec05581f7000e17a4962855f0aae172406186f721c60d5c98380bd02022da402b81950a0e03848d780fd15ae1a1448f894c818f) (q (ReplayFast.packedGroup 6 0x391c8d887b11e3a310c0718f26843306840df80bd18aa38c41208e230d4e0862120c48701c2391c0108147042a4b4c1e483cf25fe1ec408840e181c242aa11ac1bf046731548d08e4282170e8c92a810a8433037471841bf8132068206ec02f00c60ff483580dd0fce410a0d0c1a1017a06fc0ff81ec8343339410480f7037e02f493f874b0f7a50bc0d041bf8432339c0df8231800602f210cc1bf017a07fe1fb80231fa506fe0ff816b037d07c60f88150837f07fc6728209037e424476341bf8202390c104927f0ea6140c2a5838b0bfa110c0df41ff83fe3392071c5b101c507fe0118a790e9e3d9471f91b118a907f600c8e3883eb1cc437c8357032907c67bb84dd233107b600c8ce283d746348ba41e98a5e143c0e8c813043628120e7c50f153d072634e9204838f026c319841120f21b84345811b0e5d07163da93f701a506fea008e22803714bc361801a837b26a44e9824913d9015e0b382d700ad06de24385090d4e12c20d8c4591b0906be30483531f050686750906b1b25067e2848a9e83230feca0f40bd9c2e02f472081a1033e3bd40c88c9e833f068405e819f1caa023462c91a11abd068604c8e57033f390405e817b82f64c9c674419181ee00849c48daa82f734bc07b8023041242946d440bd817a385a082c451089e2eb205ec1051c82006405e8efd17e2303475c852f01ee36ac0bd8067029202641f68c9f004250749bc8ed107123bec221854508222abc26591f509261aec0cf8bac82f70fec6988023106e300ca36812188861aaa05ece41020a048407b80bc81c708747ae40bd8132038c0bd8d5f017a39620bdc3ed013205242b78d5f00c60fec21187d70fb21ecc7e681531c4e31645cc8e5b040e008419494b71da2495c297847d088611140ee816f958a047c8fe41219c8203dc055812102d707ec0b0c101295d048600c8d0f1b12047610490a6820b041472080991c964b9c62c410d8002512a085c7b5038904167208105021634c47728c9f003e03dc9a58daa8217390408280f7021634949738c28821708247df88f2820b39040828d311dca006475c921726ea3bea082ce41020a023c08583fb242e0ebc0fd94af031e043408e8fff153d047611182090ba615142d685632716206440f874d0ec23fba086cd3326723b9a085cd9f285e32fa083c0f7197d04160718e4081ff1f5478e8f2d00024f92075c67f2795038e00c8e34805708242d98223080e174c1b18f2d1eee20b48cc92e50bee071c89b802b068a0a42070c76101fd037e0118209078229e206dc2070d4e2fca061c10114c1022636d85110df62b2c9eb8f990112531a059c6910de21a4c1f24091800e33ba03ac413007e1b6c1fb85130faa03ac92187cf043a158c80984e7075100ee01d8e4100ea030c410803b0186036c01d80c3000e02cc713809106c2081400c802324fe1d4c7fc824f043a4b847038ebb024a00fc2098cad21ca257a048ce271cb2037c62c80911c2d037e5c987d71b8e1d34092907c816701d401d8007029639641fc80230d9602cc601407580763904061803b00ea036e0468ce880eb00ec72593750076001c72c403b80ea00ec41080c280eb038c061810b0076036c08280e308061b6c01180df000e1bec1f58e23040a03841b080611b86122c09280750e961e5c2d8810721c64f5c7cc88f102f5041e7118dc3024a043206fc0e300762e4406f403b8076038c08580c28077036c08280e3018600ec7118205020d04364c48187151100ee36d86fb000e04340b28e3f0a1a00ec87186f10d26015a086c10d1c7e01f4201850d1b862e3c7188127011e315431a932f22ae2e5c919410d8db61bec003803f0826043488693071c7e143401d410d8db638fc37d80070a1a104c01f8dc3024e050c4bc8989260e47e2085c08d19c9041e61c8e3e820b030c07180951c25038e06186fb000e038c37b93d71f324c1c047816f2026486c1da8ab115661c2c53740e381b6144c36d80c31596041404780e2820b144c01f841323f2087421480eb882600fc28984030db61f743ea9243103a1f3c2b18f9107520f1427040e98032318a071c3b51569038695f8a1081b7031c06d80c3000e03841fb851301c6023467740e3884a1f5c3a68e2d24fd0386061808d07ee144c00380e101c62ccc06f40e38d9610943eb874d142e49fa070c00701860fdc04680e11a5647340478c2c81c34ce472840df842e048206dc0c3000e025470e40c38186036a05dc2050175036e37d8b8d001d031e0038e4681871bec060c5c90656003a05ed2090faa3c748558c5881772fd493f40b3829e110c5cf40a7a6963a1a045c15502b24042043cb0f204d020e28c8f3080ef008c5e34059a53201563fa9234807714cc565400fa89a003a019c2fd074d003e01d8033001e0154365807680ab00ec0198059001e015403bc8ad014d01560808083010d013e32180770cad00f601e893113ba0bc44f2403d807a0c1c17a8a36807b255c177894a80670164007803d0d9605140808c3d006607ec02e804f03261dec152846729d1013e007803d00b200cc02e800701163e640274033807a022c0a28059020230f400786c50d961acc1f5803b000e3e640198193175e0a6c476913b24c218cc89c892327aa0c7c15280bb28e2015405940bb91da04042c1803901670c34a104033807a) (ReplayFast.packedGroup 6 0x1ecc0efc6bf0a5e0514a138ff323b5073e22182ac821b03040e38003006a40ec0e78d331a4a043465f41cf800603040d881c7006a40ec0ef92670faa3c740ff8cbd0446073c8a28cd283ff143c7ee8001275632ca086c10d1fb9077e6628d2b2962073c0ac8cda838f03040018d23011e346c0e386bf163e2c740a281de838f32ec68c839729ae33441208e228183023c0e3800301821724195800f028a1724195852f0d7e44fca39809283fb0fec5ce41f58a5e0f4a0f4c6bf03bf024c89f40c18182071c001803503be3a349ba8e8083bf030470f81c700060fdc28780231fba3f7c221935326e2375409291ec8183071c00180350182008c0ef83f91fba392a0efcee7269636b2060c1c70006030401183f70a1e05dc7ee842104061f5c3d987410a8a17a43608ff6839f0404a34812f182619240bf818103e9071e04780031c92384c01a81c70a5e1afca3981cf1ab6390429783eb0d7e4d84a3983eb0446370c5c6914501264e420e7c3eb17ee37a410180931305071e71f94d71e4106c659a800e82df088c9bd416b9fa24822053c023014e35d20aec2051d3503a68da8072800700c40018e1a817b04ac6ed8e2b00ef01ac5954003817a00c470f807702ba384c0748003189e384c07b83f7102e4a0c1fb8021202e019c3eb87d51f921ecc78e8ed10886385429783ed02921fcc55791f509961dbc92884930aaa1a7435d82032796071c70e40e99c2605ac07b80e9003235a4735850f239e056409f8dd082d70fdc07b932518c650b4619415d813201de03b942a825b1ecc0a1811081c700647084077817a04b407180311c3e01dc66f415b803233ca03bc0772322110c1fb922680ef056c08083f7283e01dc09c8e8282b700641fb93391cd504b60188e1282430f241ea887481c700c405e80e31c2503e674192171d0d038e66f890302ed02167fc881d1e3a00aa02dc47712e900c607b812d1ac604b473280e301f202f4018812d00b614bc0a4808517e20fdc0fe8c5d004241b4a5b8c0303b6151422191df155e47d4265849509261554950863281f3016ca1540859cba4bbc62e405b825a3ce4096803101c602f402d816b03f9016e732852f00b6073c33186230cbe3054a39805d2172272202dc3f70132048429780470a1e073c20f805d00b61f544e189191e3a039c07c89a1010a05fc1248a7a81f30aec0ae815b02b203e47048b6f16da077a090c0191a262ce401182050242300a096c03101c602f409681b102de03dc6b3801902921dbc10183f701ee14bc0f491550042300c2218aaf099647d435d8d5916762cf42aa8be883d303dc8aa81a19ece35820b7c1b101c604b41f68031017a0fdc0a4876f040606840f481ff02de141c0c784250fae1f5463087b31e3a009c76890f1088640046e7416f8466018c1fb856f18c22eac01092c3283a52dc0ee8ed10a1e1114221816e846731849bc8e6683ff006471e41e998c2468473041a181c604b405e8031036205241f692d307ee14bc0ff823303d2068412693790846474c6e6424d80c60fdc62f8c450b66143c1b441a18a5e0fdc20884230faa3c740d080212586472401394b720c6076c07992130a8a055410e9253032906861fb8c450a1e122c0ac81a1061d07fe05e80e3006206c429783bd039d07a61da81ce83630264096c031017a038c0d881e9285603dc126804702960b941fb84a50a5e46441ba801b0886199c0ff850f083e25e453d87d9025a1f443b48275090507a60d8803101ee038c05e81e9049b07fc66341bf9b6a485c6dd41b1a85600c407180bd036206fc0ff8cf0837f0fdc297919106fe07fc13e824d04064b6a0d8c0310032018c05e83f701c606c412a81ff1a2e3374287841f0916056450091d10faa06fc69f42558a5e07fc409824c84a70004878424d87ee04040a28c3d049a04e421187d70f6633ac2a588b309c60e12126c01907ee333c232850f02b20ab45608473123106c601880bd01c64a6c0aa83f722860ab2018c0311c8904e60fd94ae8063392407b80311ab5047e1fe91128063038c297811f006203dc05e813902a608cc62a8027049a094c11d81b11c8d094e0138021029210142978feb0136094c79387570eb2076c3d983870712110c2a28aaf09961aec9d28be884a708747ae8dc30b6246a2126ce31151a370a119c14907da14bc24b914684630a8414f8045161106c62d980e104464b3426a8a2882c3159c0f08290827300c4a15411f806203dc1198d5a8063392409c80e3013203dc05e81fb006232ec0b080991a161d9c8358cd10f8e04d424b8761230e467a018c1fb01ee0584011820900e21d2c3de852f046206c45a38d8517b63edc4e083fd08861114018838f284e047c8cd423180460824038874b0f7a41ac718413982724c9c72140e381c6393c05e823101c609348e187d70f6646c462e424d813202f411883f701ee038c12683f7267252c40ac839719b1093699c8cc2848348bc09487e3266508d622490c920d508c60718e44837f10440d0c5b109c9038e0df80f701c602f41fb81a1013208c46ae801907ee315c01094b7004e4de49618545242639440ed82491c66143c729821d0ade16ac92986070e3e29ea118cc57004208c480b8da084634684726421988224f3a0dfc23101c738fc07b8d5b017a121c0df8405046a086462a802701c2))) (q (ReplayFast.packedGroup 6 0x12469e88fd1f7d012625286d301b638ba01ec1010056023c01e8ce11c56082400c932724fe1d343eb80490272498c6be4049804642946bb403d806a00f46768205018100f601e8035005601240e381010272081c294808f19ce016c7a184230fae1f743ea8fc91ff220740e880eb1981074621187d70f66152c45983850d3a058a075cb2701d634da0e3c207018314a4080821b0181039699392631b41030650280e51201016e0a28f37020230f409c8039081e0cdc29491e10dca501c3d7873502fe3dcc02d84ef0d760e6c48e4049840e00ac01e8019006a023c02480c1162e32e4686842322fe1f5c3ee87d51a2a3f247fc881d01d5030601a808f0056478400c82070126012409291a48127351c8538cce807b00ac01a803d1c5614a40e3403d894a0fc40158101006a023c0608065091204a4120840f027200f40498255040a074212acfbf03a3233466140938d4e081c0498f43116647ec69b4093840e3efa01ec4a50a524784049821b045e00f43c581d0807b081c01e4241806a00ac25283f1018204a400c904d048209547df8d1284ab41343538049091201948fd93391a29090600c904d094a14a4049821b03a103068f08101011e030409c82412986095499c8cd884ab129410386a71166482c66b4241811e4784060840f094a14a4049821b250a08bc01e8fbf19b100f625286a7007a2224507827f20ae1b520e8c515125d071e28a81d0818300646a3934d199d00ae04c8e130056339202dc72f0e66203c324826e805700ac01a81c70246016c96484911c4644fc060405b838e00ac01a82411d9a049c02d4241a9ae0432119c40f020206540b685730c92072606a86471551071e0158035038e475c72441c79c92071ca6b802a838f388c1028e75111506c60938f488057384c0158ce4821b478407e40c1824a016e8f08df88057392472281c7006a14a4047802b081e016c0608d931b3612448f8810d06ea1b0c0a581678e5e1b8c1ba91e104fa0cba086c08f1c46095c10485290481030601a81c70056016c104810d0182048c0b385d306c615140ed8375007200d420783370a5204040ca816d02e61fea0b3c0e91d9503061ba805b041214a403987530a06207412a80c0821b0824711810d024a06c42d98223080e059c793800114f2400c3a98305284906c68f08df6821b00ac02d82090a5201cc3a985031ff220740608223248a3ddc0e4824e8183103c765849123e22fdc01c840f066e456476c8367160d016e047810d1b3603041198e2306ea082429480730ea6140c922869d0e5e04040a1819511ee25e427c805a821b043409391e11b8504360608e2306ea103c104852900e61d4c281881d021a06c412ad245207e3dda0d8c0c11c460dd42948df7041204040a1819502aa48e40568a60821b207424e81690a021b647bb8e468183082409586a700e61d4c3a885031e7e4f348f08df70912112425b402b8412023c060810d1c4600ac6c980e9a6564642015c375041214a4015812301d21b0c39786d902024c0c0aa8e47080e3ddc40e922481d33b2c0d88ea080570dd4104852900e600ac0d880e91d96055424881212322052c981902d09f90436047810d1b26095412bc12517650956294808f1b360824120c0730ea6140c922869d03ff3edc0b1c443284d0436104808f02c604948f0810c82c7082429480730e963c743de802b105a3b2c94f8fb708e611bc47a402b8e963c743a9881d1ff200aa060c08f018207fc0b18233824e2eca0ffc3750a52058c09391e11bee06c46f241638a52023c0ff820900e60dd40b18e4683ff04cc11d8e4710b624f2015cea917922f3401540c1811e388c0958209018201ca0e3c0350a52105478286e50466071c5f88ec90f5e1cd4a03849122fe11747b984ef073618141f183cf25aa1ffc8ee8982838f08cc01a8209038e485c120837506be1a7436181ff1d8d09061198035038e0904711424d87361812120d217041200d48468241024a42446f94241a42e456472141c7838e0dd41af86c31c7d071e0478241038e45fc6c94241a11a45fc07e41c78412071c7184233806a4234a17899f1be907fe01185d083df023c6ad41c78dca14a420080e900e605543a5844d106906c611185b3005e20b496687590db23f24567872e82cf088c10287590ebe3f247fc9245060a093a060c0c11c8d058e3a9881d0a061d2c03092450d3a1cbc36c8f771b0a22bc6a4410d9bee379489e8d4881831d2c78e87530a064f346cc882d1d4d024e0bc8187106a0f8443f40358132000c0608093006a387c5bc8cf51626043491d8cf6821b33e495384870a1e043478f8cca821b04045898b7928d205540b38163218607bca578cf2806b024c0608003006a071c08685c9065648f42e4832b028a06c493387d70faa1ecc78e81df011e331c8cc815502b251a466e41b19666457469f410d8182000c01a81c7207604347ff8d331a4a3f7400093ab011e32fa086c0c10006071c04980352076023c080850f08421f5478e87bd021a0e5c0ff8cbd19a6088c0ac926a821b331483581391a29024e0608003006a024c70f8cf519fe33e428790530fae1f943d981df19ee0e5ca6b8449290e42c2049c08f0182071c00180352076172419581b1021a0fac29786bf28e608cc6998cbf2896000460180931f9508ce28784210fae) (q (ReplayFast.packedGroup 6 0x43c48f48cc8818300d400b8209225d024e28d86690fb640c202fc03500be204c00b912f0032024c68080a78a360ebc54f818f0271024e00b912f06c207b409c818d20bd017e99a8035002e017c1038903196e341481889fb0a9619a43ee82450b25017e8978093198232dc28d854b0cd20d84351805f0e2d024e67083fb0d4622cc675406f87f6108c3eb87b31f921f9445985d52296349a01ace13013200d2024c32701aa193455440359c8a01246728035041242442548545018609f495181fb1c8500d601a8ce480bf4a444224035802e388c3518361006a005c023810100be1a8c10383610176037c93f821f0a961d4c7fc87a304a2079c18a81251b85017e37d91e122ee304c3d5911b0d9e0ac456e4035802e1bec3698035072e03f2024d3351ab500d641889868057088c7284017813200ac01a80170092023c70f800700be3d0c6638d3f289600049a58c031a5a110c248852317c1017e003805f2592124429188fd24da3eda02fc08f00be36ec9ba8da680bf0fec70f805f24c6088ca2587d7262200043a687b30406428c47e405fa6723bca024c0490056005c0038035011e017c67f8f4324121f5c3d991e103be535c6658cf71dbe383a02fc639014e0fe403791e100bd01be011925c80bf498c3eb874d0f664ce46ea80231806487c3a08443024604942a288c8809300d40158017000e012404791e100be48243eb87e50f66077c0378cb1197a145422484890966535c0948cb680df48243eb87b303be512c000934b19cd017e7a18cdb08461f5ca6b87e50f6634240ef8d2b0a2a04a422491e28093012401a802b002e001c080840f011e017c03783f924121f5c3a684d3004618e439c927f243e15141018205132e3c6a037c0230c724f946d2405f8a52017c111920928964dec98887d700020554101874d00de048c0ca935b0a8a46e497b85e880bf478431c802307f6498c85287390fae080c2a2874d0bd201bc3608c82809300ac00c8017000e023c0248f4319723454904944b0fae00043d98fdd03be3432024c02b003200d429480170b920cac003808f0202478402480c107f6017c111920928964dec3eb9311000205543a682050f1201bc091915d0126065202fc01900463f7431c8eb2809300d48f08101005614a4003808f076603041fd92630fae1f543a68f1d00923cb41118025144a017c7d4823f06aa2aaa060c0191b1e351c31c92091b0e49043eb409386ea06aa024c0191bda07d49108eb2807b00649a58d8c802f00d401e8e1f0056023c0248093002e33f46b98e85004631e200bc1010a52050c1ba819502aa023c00b8cf7018232d200bc1010a52050c1ba819502e605b46ca80e3011e2de420785730202005c06d8ac2802f2de4080801701b74e5c1054093894a0404294814306ea06540b981551b2a2de4047809304661ccc35e827d1551024e00c94b11ad1012601e8b791c3e00d48f081010056023c7078049012633f46b98e85177e376c00c83fb092205140928e71243e103c3a7874d23e23d943eb90710842110c23e847b273a035447c85730c91024e0248035007a00ac70f8cdf011e0404481809301b604e456140db8126005e1fd8039081e0cdc2948b790202008c0c88fb717b63f5c970844308f6151423e80f9284e32548b78491028a1abc35d83cf23e24e7406a80cf0c6615cc32480170a8624441cd890a81270064735802322fe4b847394049807a00ac047804919fa4d346b94049807a00d401591e1290e023c0248cb51996016e22483dc8093240c7df403d807a0404015808f0092016c0498d3d1b723bc401183fb1806110c94a4093811e33c400c809304120474011932725c206fa049cd17023a364202dc0490056023c02d8d3d269a36e202dc049285e33c2024c02b007a00d402480930a520dd406d8101028606540b9805b0a523654080819502e63cdc0aa808f0466368c4c0816f1ddd036e00c81010a52050c1ba819502aa023c75880c11b19024e080852902860dd40ca8173011e024c06d805b1979036e2948375011e04040a1819502aa036c0b9805b0a523654080819502e63cdc0b6840f0ae608cc693898112c627ea06dc0191a1a32e4060d19107f6073a049c0930a520dd40808143032a05cc02d85291b2a04040ca81731e6e05b420785730412023c07287d70e9a49fa049c2090032023c08e80e91b0d016e3618166809300d401e802b00921294080852902860dd40ca817302aa365479b808f00b600e420782330e661cc435e84f915520e94193805d0a2a098a02dc01929623632024c4a507e200d40808529007a050c1ba819502e605b40aa8d951e6e00ac047804900b600e420782330e661cc44c084ed0d621af427c8aa9074a0ea413c832700ba4bac15784db0af2171a02dc019296232e2024c4a5006a0404294803d02860dd40ca81731b2a3cdc0478209009200e420782330e661cc44c086bd09f22aa41d283a9064e017497581bc8093082401580350a5200f40a1801923c2023c04981270a2a25e201ec03d011e00ac060804900b5030669e8db911fa429a02dc02b006a023c01e80191c5e0404103805b1a5a331c68b852307f604e40e88d3880b700f47178207005600d404791e1020249fc3a7874d1eca1f5c02d814524c6354c0118deb024a0e1c23e88f680b7498c6d34049807a) (ReplayFast.packedGroup 6 0x104408e821d202a3d7441c83e307be0514234886e811734cc045810c82c7057c06dcd3101b6473c0aa8159273103ae05d80eb0012058c31c83eb083a001c248852317ca1f5c645416387f600241f584910a462f9413040eb82c602ec40b801919c603ac676410d87f6473c956810d20c5058e03f8cb300420fec80b802702c6108c836832924261f540e182bb1e3a07948318775068608aa0b1c07f1966057e2d983f924121f7440e85f50faa3c740109017004e41b419493452426418c06b82bb044e089479140818b660fe490487dd103a17d43eb8fc90042300c22194b70a46509c34e93cb19662c34040415b9dce001c772414d9c9e001c72841018cc20c9205dc09d083a0404003814d012a02ec6738053264902ee6738101083a001c01080bb2696330a05dc0210a2a11249a591b101764c82080c095020104e64dc801c8203040409c8e5124ea0084992806f23c2229c6a84139820200847a1922c82030fe408080210272018400481c100fa48249ad85470a9a1f5c3ee8b3918061d3440e921f02b6488409584470956129c3cd85bb041a1e043bf87a50ed61e0c32c865b05160a34147865d02be17ec8e7822882b748243eb874d243e0fe40108c0326b615146ae812308860fe459c820320da0ca40ed932c827343ac673411d804e3c9c8f7802700423f9c793810d88fa4edc3ac4101812a01fc7a18021245a01fc7a180211fba16cc90487dd103a17d43ea8f1d0fae3f2401087390a92153c6018b21197a018c013906d06520204831927d0f4e0aec2ea834301ae0894341861481ff0fb40338ae10b8610440a494590a463f9425f8a4d08ba1cd207ec0191a1e143c94e87d51e3a418c94c81552536333a072ccc101ca335ca358d2e81f3084435f837b22b61ccc5f6825f0abe35ec33c40eb8a4612441f5814517c23f94359844f04221244207901924c24762074c1db01e62672072c50f1a5d038e0b492f081bf438c30186c10661036e2878d30818f08749d8407387f601ca061c2130d820ba419a40b785ba1a5c05b40c19a6a4a6466e40bb8d3a1a8473d40a78df6000a042c21b0065020e3b093b480e70fe46ba407182c6300a037c3f703f9017e102878c80ab0fec8e1848702a21f5201ac209006a01c2027c81323ba33b201cc055228900d63a980850e95005e01c8035000e005c01d804f01320fac24885231c26337c70e8be52069013e04c803919be00e4027948d1c29013e01c8cf5006a005c01d80391cee06c4424403980be00e401a8007002e00ec047840f066e01bc02780990476124429192c907d601cc0418b930fae1d343d98a771965020e6628e2d225d01ce20784910a464b241f585c906561bec0398223111a28a488583e50b7e238422e890d227604d40c386c505c22884517870d143901ce28d929d0fae2f94677405d86c202ea027c099002e01bc01a808f000e01cc0278cb3014e339a027c06f002e00d4003805f00e60fe437d80232672146c8978739040615142f4804f00ba0ebca08405d8df601743348e4c80e7023c03983fb010634ac91b87d702020e5c3d98cdb1f823b7c684408380460fec601883724c61ce422187d70a8a1d3490f8123299a38b2039ccc5291a3692037c05f007200d400b803b081e0cdc04780070df601bc03983eb0a46124411d885b111a442c1f285bf11c211748578145121901ce04c8035002e00ec0378ce5006a023c42d801700be1bec03980830e8e0ebc0fd911b28e1020e10b80070df607dc11d8e430cd228b2039ce23021a0d841028bf500e501be063803480bf017c70880191c26017e01a80170076017c03780190132338c00c92c9006e44ba037c08f1ab6005c01a803b00be4b2471183610132031c111806f044620b43af8ff91332093a037c0bb1a15017e00b805f006a023c0038019013201bc65c8d871b1e008c28c83f901064dc46bb812723d2351a037c035000e005c01d805f003202640378d0d1a2a029e07f920080df02641fd806f00324784719822307f6006428c92010fae1f5498887b31e3a080c1028f2d00024dc40918111035501be00c8eb30046146404193711d32049c8f48dec80bf07bc04c8ce5006a005c01d91e10202031c71f8e31004600bc89e882d040a1d643ad8e230e9a1f048df9203210e37ca029c3fb07ee32fa01ac099006a005c02f805319fa2efc45f802300320fec738851b269610847ea8e850fae080c07381450e9a1ecc0888ddb0aca487a029c035002e017c99a8053196a0fec21387d71f921ecc080806f0202005c37d8cfb0a9619a446b838519ee110c94a81451c1e0354351911b0126175c180898480df04e40ad4053a66a00d400b806f03f6014c897406f802e01bc28d80231ae2152c400406f80de07ec85380538406014c481406f8322386202ec20303ee2ac402e8ac680bf017c01a8ced266a005c03780230a364f947ec912f1b46110c1028101252a38aa037c02307f6146c21294c926e21f5c10182050246459202ec05d032627341258a8480bf00d400b80c103da029c0608035266a017c00b806f1982152c81887d70202050c13e87b3170901be00b803501820fec21187dd0e7a030c06d83fb00de148c0e88cea80df01bc3508ce6818700d406083fb08461f5478e805f018605ea06dcceb0a9627ec122903281870fec67590170002))))) (q (q (q (ReplayFast.packedGroup 6 0x110c3a6907d02465334036803680df014c20e800700de01cc05d80e5004242947db844301760fac20e800702ee32546d640bb804248249bc92e10fae080c102901f0d96355a039c0530176080c0778dff00de090c2e4832b083a001c0398e5907ee108c3eb901f01ff1b2c71640bb80a6409c3a687d71f6e110c39d85451bfe01bc12185c9065610740038073167210a428d8611017503be6ff806f00a6090c01085c90656107490492e10fae080c102901f0d961afc47e807500e6389a037c05300de030c06f40e59aca036e1fd926320da1f54122941481870fe49bc80211fba3572037c0e501b601bc0618203004210742e493e502b6499c09687d6818710742e4902701863eda072c05324120fe4a5b854500424b8460180db00de104c20e800701ca0ef496594b481cb1f7440e863f0a8a080c3eb83f9007e104c03e80610b9210742c389970a663ba422280b9043a091c6568a7a81b7036c06fc41d0b924b9c0a640db883a014c5e1821d00420fe490494b718061f5c3ee87d9103a1cf47e680db0b0e078c40287870ac61e7206dc63f00fa01842e48445017302e42dc879b0bf217dc34385350f9502e632c865b0bf501be05c805300de014c010841d000e172406d83f702ee3f740ae40db9c4e3a7c0ad40c38e9a1f5c933844902b502e602991e1083a001c0378c83108e1124728406f8042482497087d70f6646c47fb405b81b60274007c00f00b6036c029806f0172107400382130d962df421180190fae407c61140b9803203fa037c06f16d6006463d9339184501be00c8c7b1846112428a932f247d015e03185b30fde48d2007c0db013a016c06d8053102e01bc05c800f012a04cc0048ae5183230b461580630f4e121495e80571015003e60e809502664784109837301be07042c3841d0186003a037c41d00a6036c02d80e500de001c04a80ee80df0254077814b0d964b24109839d00de311409a87d70faa1ecc80f8f1d1e8230641298c28826b48242108ca10a2632ba072c0db00a6039405cc0950171039606d8053026a039404a813a826b016c06d8053188a050c60e8213004604d464c9203110e044209dc009188a30b45968c2a826b0fe401191b726b5047624b813b13e502e605c8c1c81ff308c03f8c8081731074003800880b7036c029805b017203fc04e811d104203ba08ec3eb10421074003810d826a125c8bb918d016e0b7420d862101cd03fe06d809d00a6314406d8053183a03fc20e80950012001c08640ff824a311205cc05b0922148c08e80ff026a05a40718681257a02e47e194850a0213fc1eb8a0c823b014c62840ff81b6027406d80ff00a601fc60e40ff80b6036c029881701fe3172086c16b18bd03fe1f5841d000e148c248814517c2457c7f2844f0d663dd4108810d07ae103c86280ff122e065c319410d84220fac248841d20321d8c86283e5077a221443282f5113103fe00c8af480b7036c04e805a81df002460e405b80a6307402d80530a72036a072cc2700fe325a02dc0db013a014c02d91e1183a10740038785243e05ac3a68c9916ca328202dc0db00a6311420e800701d6016c616802301c9016e04a816b184e016c60c40eb9896049c0948c2081cb03bc64c40db80a6313a039c77d021a0362029c05301b601cc072811d1c3e107407b802101fe058c80b84230faa3c746aa802702be03aa0b1c41d117e3a2c0138513253a473c3eb87d902b21ecc7e681371bb503ae836832920c6484c0e182bb06860794115877480e703ac40b852300e6402c07f407381d6014c20e80db01ee00840398c03088604e6a2c942a823b1bec029841d01b603ac07f800307da107407b8021102e51643ff8443011601cc60140ff80a61074a1580db80a6107400380ff01b603ac01080710076387a038c52f0d7e01c207fc0ff00a603ac248841d000e0524a2c808d227e110c0398e1f1da23d94a0940ff81d6014c07f410d89220fac20b806907ca16fc8858007178611741aa913b0de6420411c896103aa191c0eb85ab0f0d03fe9648e0f09220fac20e8007192a05148f08443227e3b4470f8f650fb22e4c67f8ddd01fb049442340eb80a64b9c70a4049828215bc3728375215240341af817d009201e2072c41d07f60fdc1c140db87f20fdc74640c19092049c6ee40bb87f20fdc77f4053812a014a049c415081e363a029c09d00a5022e1f681491fca5164291849100ce105480c8a4d01fe0cf2029c0bb01d6014c20e8009000e01bc00c80c11672108c10187d70fba1d3480f87ed243e1b2c06d80090d961a740e0841d000e01bc0fa808b1b763604180809281171074004800700de07d4365869d0382039400c850f011636445ae80e71aa503960928d5681b7487c6c48b4d1c4e04940738d4a8183070420e8009000e01bc2ae820303ea161c1de81f720da52dc0ed858f0a8a26ec88b9099117204e2029c0531965022e33486db0e21014e07580bb0116009c02980210846300c3ea84431e3a33a48788286811702ec075808b00a6008406d901701ca4c5c086408b81d6014c05d816301fa02ec40b808b02ce15bc2088021023a043410e8155202a223c7ae860707c60f7c2e286d90f564bc40a2846902de133c283869d253a47ac3eb87dd0faa1ecc3f68f1d070e030423f871082df051423484c882cf14bc1bd8d95107a) (ReplayFast.packedGroup 6 0x15e2038056810316cc0408f4680af144402b40818f721ec42818797186e12146484079881e12441f24073a0ee13ea038c3c50f85019e0028e3e80cb0014672405ba3463ac202bc48b00ad01560518016800b015420e8017000901560518004809319a46a9403da6264d4495d40379e8a3a32016c127247d00ae78e81f0804b090c0554019873613ea007cd610446397a006c34103290016006801918a600b40128153000a1044015802d004a0fb400783fb001a00dc01e901708462bac00087d5023a3c74622808b214100f601e800d18b500f600c800d18a600940168153000a15bc208805b0486107401b803d014e00ac00783fb001a108c62c8c6100923142029c56f082242cc92a846680931f5c3ee850f040e3f247fc87ed00e900f600c800d18a600142b7802d004a016c121800f00f600dc0a983ed02923f94a2c841500ce022c1388a4d053e3ecc78c40258056009402d4005800a003462f402d801a315c015802d001a34a2016c02b001e0fec21187d70f661f9400691e1229636c4622402b801a0202012c00f07f6003421187d70e9a534c60e400f806e107402d824322aa0036029800f006e0014012800d00ca00ac1fd84230faa3c748318155003238d494c929b1b8100ae19483fb08461f5478e906302aa41b4013927d048a1f743f68ff90fae3f24079941d1da2110c0109389083a00ac016815300aa00f472a92991b9100f620882430ade029c02492990079015609e8ab8807b373c01e8dbe8093396c713803d88fa01d2016ce5725323dec6e5402b87f6108c3ea8f1d20c6055419480f31cb23dec94c8dcc801b003c00c80212396014c007802707f6009421187d51e3a49f4015832901e650747688443083a00f40a080cf001a1ed4016403d80a6003c1fd80731ea500b682c821907790096029800f283a3b442218037083a090c09c800f004200648e5800f00a600b419483fb08461f5478e906301ae05543ee87ed0fbe03cc013921320da09240f08221043e4d14010941d07121524768844300c600dc20e824301ee02ac0158b87028200f40678529004a02bc3c48195077a1904804403d81e6110c0108141019e02b439f87370ee246c423f8659180a11f438a402b80424d2c015402d80a6003ca0e8ed1088600dc20e824301ee0064010802d007a3ac4a2c80731a2500b6029800f283a3b442218243006e107409c802100a6003c9c48037005a4d2c775402d806e00140108053001e00b4a0e8ed1071218fc2219389004e018c20e824301ee02ac0a080250092146c214906d06521f7c0ee80f3019e02b40cc873e80934d2c778402580920092016d34b1ddd003e0298037083a090c07b80191ab200dc029800f005a0154038841d048603dc03c903d0406068203cc00500a600dc20e824301ee003c01680551aca104403880a70ade359403c83f71abd01e681e820308461f5c3ee8fc91ff21fb46af850f02a6359c6ab80758d460d842ea824f0e2616c40634071883a090c07b8cb3083a090c07b802120c253043a683f70fae029c8188dae80ab00b40078037083a014c12180f7000a015403285230922019c1f6814928b22b8426684430b621a7476887b90a061754101876e80cb014c01b841d048650aa02ac52309220064049802100aa331403383ed0292516403c83e5099a110c10185b10d3a20447684055a98208245368fb70d3a200a016c03700a64b9c20e824301ee3572012c56f00ce14a485490bd02fe21fa007c41d006e01540294005804a003c02d8223000a42d432d8ae90059009602d8037083a090c0029154801f00dc62e8005801e014c01b802107f2300c22192090fae3f2420e824301ee4de402a8005277e121424b8f610f4d001601083f91806110c90487d91f9a1f5c3d987d500ca04c403381370162427c0128005003a0b0c13e848503361b5a032c02107f2300c22192090fb23f343eb8fc926f2357459693cd26fe351202ac2431ed900b611189fb00c600641fc920928961e9c85a87dd000200b440e873918063ddc2a785490ad210cc811400f806e003c00c805500e2019403a8c2315ca039a032c037001e1074121805500e203dc03a8c2b15c62b7c60d8c19044627ec032801907f2512c3d390b5000200b4246848f0e7215a42a79392810300dc62e40718032107412180f726f202040388b0b01ce32e2040d2090faa4de420e824301ee01c46618cb10b66502c040810680e34de4010841d048603dc1fc94c11ac5015620e8037001e090c07b8071012202ec6158c271832478402a8c28817700dc007807100e90246007803700e201d46158c27165a306a03ac02307f200dc1fa4071a4121f5c3a693790042107412180f707f247cc53c9140806f513420e8007006e317c0388037183901c6011807107f2482439c8c030fae1514221874d243e048ca66407180b600dc60e8243004610c4970403780e200dc05d945303d901c60389453017501c601b80910176514c038805326f2036a038c08d00420fe46018443241202ec1f58037192a01c4674807519e1036e01b8cb28123107404840c3848a02e205dc0df0176030c02940bb817600dc010841d000e02349f28d2a817700dc1fc8021011a3332039c0db0ab901be2ee89ec806f01bc0298019083a001c71d8019048600841fc920925c252dc60187d70a8a)) (q (ReplayFast.packedGroup 6 0xb201ec0a5005b01ec0d7806d006200b401e805d02e64f740b5405d80f601b4018800100ba018c2d9860d0f6246c4049405d82b64f740af403d813a06ba016c099035d0006000944d00590006016809f00f600b40368031015a101c01e822327ba05cc2d9805d0342051c10a91e1027a12246d880f90eb21ec479380010221017603d802d00da00c49ee80ad080e018c9f7848509123dbc09e403d82de01ec016806d0062101c03185b3007a46c43d887970912478404e813a807b00b4056809d01bd00b6056807b03ca00f405585c900fa02e4016807b03ca00f405585c900fa017405cc0230446101c03190ab072a1d643af87b3103a02e41c4405d815600f403d81e5015a01749648c5680bb088c62b8c510c72017463040ab80f60794011803d044602b420380ab21561dcc3ac820322d6017a055c02318ba2bb45748034807b02ac224803d015201ec0f2802320e21eec3a481e7015601ec0f2803d0152267c056911c815700f405580a90a4e01ec0f280ad01ea2a0470a820f1c2102ae03d81e5015a00f405480ab0892008c83887bb0e92313c0f3c02710923edc0258115024604ac10180f303b6347a055c07b03ca00f405680f5186a02ac0138e1501b7008c293849107ce051464a8be508861d147db804b022a080c07491dc815701ec0f280ad01ea30d4627403d815a00f405593dd012502ae056807b03ca00f405580db040a0684964806681b7088c2038773012502ae01182230486101c0f380da807b01ec0f280ad007a01ec61a80aa807b01ec0f28023015a03d422490710f76412c01e920323c204ea01ec07b015a079440b80f5089241c43d887bd077a06bc2f981c10422422c1098135081e4b2c5688e63007a4c4c35a878f0745084e03d80ad03ca03d4106c44920e21eec82581a10256487a0d7c07b03ca02b403d80090155042644781ae8057101c01540eb821203aa053c007014d07167aa81c4809f090c02741d987be08b20a4c14903b102ee05d94dc840f052490841fd8292453a0fdcf97000d07dea50800683eb1c9c00341eb8e9a4a320c5d3a50b3105460c589f0821f04bc0f540fd882e1eb207cc40702a103d620380f90a4e02a407e8c6b1d062eec5dc83e709222f9407a87450eb2134207ec0a90a4e313c8f0810f1c2a36f424892c917c2383c22180fc821f47842038063021e05140408e1a821f009c20380631baa3a142d98f47021e456207cc3bd015617cc0e0800904224784033814d0922148c96480f9028a06840fb811d024a4f020f2c1f5006207ec0f2417ba7ba05ea0fdc24302a507d666f80a900c907c6481902683df3e643788693098d07b600b80aa83cf1dcc104816e83cb4f7460e402d805a21220f0c773193906c66338c9716022bfc01a40db81be036c0d8803502e502e68388445089602e20e8ce891cde074483581df892e075e5f287be83a33a247378a8d1bb1073e00f8bfe838f005c04941c590464c7c06a4059823a01640a640a38146024a0dfc07f02dd054e052801682930fa400340bb881a001a048c8b501662ad2018c0310122027c033409199ce00c60568091013e5134083903d0406027404981bf0176054c0d090ab0ebe3fe4111824f06c200c205dc14907da148c05d816e837f027409b40919966024403281450a5a02b460e80a903a206fc0e28223038e2a042f98d0f16362c648ae8d170db61444a2e41c7880e42ac3ad87c124463f340a281c316462c948ae855b00424d0ca4d80f308ee11e40ed892322362b1a0e2c1c719f106fe05481450a5a06fc0e381950386073a0cac52d07ce10241d5842e81db051422781d7038a2204233827b04fa0a94076837d0329075e56883a50746002c2b68104839f0f9c0e741c787ce17cc0ea8cf308120eac14481c71c3d075698d8a8d0f8e4e543b0946483a3024403281450a5a0f9c2f98491081632547f2844f03a244fc90683ab00e6411c152816d047a4b5a039c07309f9074603283e7028a3f940568c1d015214b466f81d503a2073a0eac06501220f9c29683ab13290746855875b0f823f34111840b0922101c2f9922308aa4d0c27e84fb08ee11e411d90770e3228aa0e7c0bb1a2506fe1f381be838f1b6c28888b101662a920e1cafd105906fe67c80bb1a6100160029336837b001473a41b1800a2bda0d5c0051db906860028e228337001458e4199800a34820cbc00517f906460028b8c82f700146124177800a348a0b9c005191905be0028e4482d7001473e4169800a39fa0b3c0051a35058e0028ed482bf0014644415d800a3b2a0adc0051cf105560028b90829b00146e1413d800a312209dc0051ba504e60028eda826f00147094135800a38c2099c0051c8104b60028e42823b00147244107800a356a077c0051c8d03960028e6881c300145e740df800a319206dc00515f5035e0028cf4818f00146b540ad814a0152048c0ad013e339c056809f015a024467540bb804242ac3ac87b3216e0382048c0c7196602ec04840c781520294063814507ce205c65a8b13183e018c203808119fa039c66581e91c3e19a406b8c95263e1d8c472807881af33e402cc51100b1031e66f80c7183232e40108f2a818f3cbc61180bb83c60084a4d40818a96020201cc511007102b600285f300ca026404e823b10b60ef45124093800a3152048c0a51839) (q (ReplayFast.packedGroup 6 0x149c010840d19c600d44eb87430f62495c84283870712076c079844308fe11f42a28070803733b40af810f0136006c02780392361013e0108d251a1a131454680f319a600e48bd401b81f20f9c296809b02be043c0108047081a02ac1dc8feb0036013c01c83870712110c2a281b10e86495c84281db01e611f423f8071a5022b1a027cb1b1632343c68b84050a22051446a8059020a2b048fb8abd08e60ad4667401b8486008400d821b009e00e41c38ce303621d0c842847d00e106c63de912880731ec401c87bd2636338a0afc0f902be02a467e415f81f2057c293810f0136103408a8cf3036233dc22491b10f621edc3de8f3f253e11549188ccb091205ec85d8e1e836333cc2938021081a0f9c2488d070f621fe20afc10f013603e40548cf319f22f9c0ea8cf6821f33b404d80f9081a057c7f583ab1ed215bc859864115a202ac020810f0a4e265422e83cf00ee1814375940313aa2cfc0c193a0821f0eac8598455081a02ac56886410ade50cc029843b086a043c2248a92821f009c692810f080a334c94c91a9091605643ae85b10fe213a4302415f8136057c8d08cea835f02bc947415f82be03e20bdc6a120dd057e0548cde813704ec04d8c5c827b05141ae409b827604f407c809b02be08249d4817387ce05ae3668fb6808750f41e78042813701fc011807b02be082453c90910e9e3d9462d8feb013605ac9d7807b0a5a0f9c5ed8fb70a8a110c0a294270992124c52d8be90d6e09fc10d93b882d708248488c5b00fe103403d83ab0ade010c1e7943d0217063c0c4810a82bf01fc627402f804639c47428e1f080200bc224909b0a2e1ec499787bd1e0e376a02dd27f0e961ef47df805a828f39c474282351d1504f660e813b814a03e208ac0a901f104360a1922881f3043403280f902de007c0138137041229e45ed8fb725521d3c2a28443037a03cc7e68f65028a4a5408a9069043636ca090c021028609f43b28923088603cc86b410d838e03e60df8064806b103401a40f5881a15bc1d583a30c0a49548744043881a15bc0218f68802f01ac00b85d881db03cc221847d10b1037e035849707c9035e0008c5e817313cc126401980321812056c4eb09e62442051c5ef0ced020e003840d0b7a18141f485e70e5e1cac2cb82cb21990206003840d07d216f41f284c103b212ec87b81f480e70004728403d8922147c2058073007a44b47dc40778dde0f3c206842b06a65212038c52b1409016623290551879012ea718fb2807b147c248908925ad00e63dd904b29a633a201ac6e50a4a18ec85d83df0f8e020c2804031800233ba016c00902d100ae00080ee802f127c250926123710006015802d002e00c401184490002009c8d893dd108e1eec09587491c1e045402581db01e62a52000c02d0892005c01184a5000208d40568035024619ac59f806b0162314c5778a030f0900060008039014a316201cc017006201ec03681ec806302a401840358fd642c2018c0170062007c013802d094a00ac8d888490f76048c09587490342012c731827d01e62d8a018c0a90145005e0168031002e00d404f93dd19bd00d600b809f183a029400bc02b289a00c400b802d02f6035a018c0a9013a0192016c02b0b9201ec018807d005a00d401c80b91c2900e601a80ad18ad00d6015803507d200b403d803100fa172400084070a5a00e405c8817028a385c5bd803d03d22a0470f8e1100e203d201ec145102e14b470b8b7b03d2022470f4039800202b4015814518b200f411181c315de2bac62981e901ce318401c8c44807b02b40168c4e806b00b403d8031015a00ac03e85c9012602e409b402d8152019c016802b00f6084405680010be60fac0a2839d0126016494d80b1021a05f4530402d81520004099402b8056027c016402b805600f401a807727ba317203bc02b1c3601dc03d800880ef00ac6764035807a00ac03d802d0002101c0318031004600d402e8077004e02e4855826504ce4b3a03bc02b007a317202ec07b00123a145df8c6d0a5a0f9c0a280571bb6125c0738be51fb639c202bc027004605640439161039e4a24101812501e6076c4ce8e2a806b01ec64f8c0b01720024745402b8002101c03185b3007a0174015844900ae008c01a918b0c1a08d4095874b0f6229e48d8881718c6383c57880770cd500d60118e1727ba00d202bc03d00ba00ac22485b3005a0004203806300ae121c284860d0f320f1c3d8881d0d3a1a8435391b1185e308460f853106ea3fec7bb405798524f7467c402b80f600c401180df0056020406f807b0062015c70a88170b6600b400084070be614b41f3814501ea03e400d8e1f0a221b6c7088409075603b40f78aa481f3240c0f88fb70e96110c8f38c4280af020406f807b0062008c2d9802d080e06c4578852d07ce051407a8c6308120eac0738289188e015c70f40f580c641ac3df87b30f36416c83840df80f600c40118001080e037c11182090ee600d65828b030069037e0008e16810301ec018802301be0204015ca790ea61d2c40e802a810300b46278e15080e018c0a280811c31037e03d8031005a000420380df0446082484881e081bf101c0318c691d023a240a28080815714b41f3842e803714c41ba8d9507ce31d40908875003620f414483df0b3616849ea8be8811317cc044405d8152) (ReplayFast.packedGroup 6 0x383c07581230306022c42c85091bae01d463440eb827e03aa0a0c8a50496222209fce0f129a2b5c0958129824a3752075ca9d15ae04440f180eb18350446a438cf6817f001c05481f5014a027437386ad0772001c1f485bd081a0f9432585e1014a02a492c8557022e203400b863320ba30ec0c24081821e001408c81f5000e02941dc840d015216f492c807b028a1afc36286b3022207dc101808118e602fc221844f1f3651443198fb71669020635986c50d7e001c052840d015216f492c83e907ca020424981d902064a5c2ba8201274a18ca088c6b30d8a1afc00380a5081a02a42de92590bc204445f0844f101a4982088c49303b214ec4068632821f001408c81f5000e02941dc840d01520fa42de807b040e179c1018545025204f40878123025e050c0c1818702223e6c11792b11c5e06cc51a8c610e7624e2088c1f5000e10341f485bd07ca07649a4839b0abe06a44888f570035043e2de800707d2103410385e7025204f4087818d0225043e2de800707d2103410385e7025204f4088806b1f3604c47ab8077042e043a098c0110366034a088c129000e0fa42de85e7081a0f9409885bd000e103410383e90bce04a41f281f5014a0ee409e81d90736085c054891101f6040c0d993bd000e0fa42de840d07ca07641cf85e70a7615ec92c855f167e158400d822f055e1bb4088413d8e66061c0c681b329ce03541f281318ca20a02094c00703ea02941dc80a9284e11440a28007190e12541f083e90b7a179c103840d0aae06a400d41198312001400385310a5a10341f485bd0232179c0c78128825b19341404129a356510406a80cf1f1e00443454119800e14c4296818f0227001c20683e90abe2aa413e81b3040e3e4c7ab91330d1504461038add021f06cc7178ae705d9042e10b8de081d3001c1f48995039a1b9400e8082817b3ad49258d2c81770a7c5e840a7800e10341f485bd0b36168405d8f9d26d6179a04ec5bd000e1034041801d0137046c39840539fda014a04cc007081a16f43028f9d25d1022e8ab8cf680ef1eac98281fa80e32ed4135811880b71c64029c59b0175007635c8007081a16f438c867903f6538c4fb401ba4b20f9408b8bd1073e007458481d2800b006c04f816f000a027c00d400580a6001400d91e100b601c403381a10d4e053403ac48902525032038c08b04e205f45c3405b803601dc029404b882a1b9441a804b20c90016029801b00b60274053807100ee0684002807480ef0504010821502221eec3a4908501d2495a03ac133026e053408e9299151a14443ac875f026a3f247fc87ed082215bc03a407180a601c404c80770341026609f801a80e301c400d40858d42147203bc067089246c43db8f3f036e04ca038c13125a60f3402ec5b702fa41fa02dc0530036027409b91a10259014e00d8099012500e66298a8d188900d63348511158d00be05480430ade0eac206810a803703e403d809b0036002401c802f006a014c0278001020a01043dd87c703c607748d890710e823ac4225840110563132029c0f90136006c01c802f006a00841048a791f6e4aa47df874b088611cc3de929f027a38ca01ac07b001200d402781050f7646c43a085450082076c0f191531dd5010608287bb0042009c02691730e8a048c3a6810f204d00d6293807b001200841048a791f6e1cec954874f088615140798fcd24ae076c8a992a502421924042402f81f200e4293807b0136006c004840d0082014c738820f006a00ba029c04100f6002402780710a4e008420687bb0f8e46c48388e6b0802275c3a182de808301ec004804123c2376c027899f1d09010603d8009009e205c29380710f763d1c8d887411d062edc2a28f69287a454c02080771b05013e01380da8073026c00d80f9009e00e4029802100ba016c02f810502861eec087405d8042011c206807b0a5a0f9c0a28105015e01643dd8feb20e2043c22192a9284e47d497a84c9104e4964118864317d1014e0108a790e9e3f3492b81db04123edc95484730e961ef494f8f1d01e61cec2a284431f7e014c756929920023712029c40d0a5a0f9c0298feb23be4e94952814504fe4bd461e8bac807301ec0048021008e00e473881471d161004252805c807300e403887bb0f8e46c4735931b1d0100e640b852d07ce00e43dd8f4720e207442218feb028a509c02c84c90926496c5f486b70c86240c41392a8809f026c00d80f9009e02f408981050f764f42082d04b206e0412089c52d07ce50f4057c021028a04143dd907108861324249810f255203cc06780d5015e4672087c2030222017a082c02120961d248139257210a080c074805e817b00848d0820914f23edc39d92a91f7e1d2c3a784430a8a03cc78e8fcd24ae076c8a980531dc6400494c8dfc80a714b49528145187a19240d780ce809f026c00d80f9102e01ec0048047009e2efc745840500ba212409380bc809f205c02780710f763d1c8d887411d063a045db854507563da42b7840522a6524c02980410b521dcc0fc861d1b060874089867680e30084013904b0e92409c0f8921f210a0134101812301d1013e010852d07ce50f402787590e9a1ecc81381f10406052c088404f80721eec7a38e89177a4a640738dd880730084013904b0e92409c0f89085009a080c0a580e88037026c07c810f0036)))) (q (q (ReplayFast.packedGroup 6 0x12c0dd90e7003200cc0228f570c9a275463e90c109fa050c0bf817d02da3e6ca73810d1c3e0c9c15781090396050443e40458136060c0c680d31f3607dc70f85a5028221e2019c3e1028a325403c844f04d20a84823894929cd00360028007002a149c1f48017150210342de83e516e6442c0198045025a00340a18183030e3e4c05681f7016a445410180bd1f7e345a006c005000e0fa42de840d07ca00545b98045025a00cc885800d031a03541908f8e801b001400383e90b7a10341f2801516e60114096803310e6442c00b85271502496400680fb02064aac4e280710da23e4c30f82af0ae218240e585aa80e300140a48016808b001400a80070b7a0fa4439840d2216149c4ca80170152496403d85e70b2e02ec7d3403396e6001c1f485bd081a0f94293899524b21b944c0808329c60dbc0c3818d025a40aa00ac005000e005c2de840d24b201ec00a800b00263da40dd8033015207d4022801901023e6c03b807900e2110c7ab90c1013233c42cb81f70117080c7db407187c201ac008809b03064154069807128f605445734079828a1b14359881518e501de14e8bdd241e4452022c0050066001c00b840d0152005400981bb00163da41f0806b002216f492c807b008a1b0435f86ad0d7208bc04087310dce022c221918513aa01e403b818302f2032c078884d0bc24ffa045c3e10022022c0c1809b90b2026c463848110a5026e076847b10c1022e59f80710c65020642f811a80f3080c2ad81f680ef01ac03b80790a12520c438847510d101e67db8d0d19a62a34692407780d621ac44d88cb1146520c22c82eb128101c6067905522310116003840d07d216f410385e70e660bcc09e4033800a001c00b801500163da4008842d0312063c067918509bd0056002800707d2005c052840d0b7a01ec1f280f512120064345807703ea01e40968c771222060c07d803303b215c42cb8045002a07da019c00500ee001c1f485bd081a0f9400b80f51212006403c812d1222040c07d868b18ee02a492c807b01361ae43738033094618c482e857102021822019c17d030616f4003840d24b200cc0388f3b037501e6002800707d216f420683e501ea242492c86bf09760764488856b031a05d414e920f016a44545ee4077800a001c20683e900321a2c2de83e50a5a14c40968c770fd201d609781430be10066002800707d216f47618017800a16f4003840d24b20fa403d80170a4e265405283b900ea00441f080190dd61b9403b807901160514040408b8c9a439c4ea8c7d218213f49f3817d02da04341574081800e103429383e9132a16f41f08019001602a4227808129ce09a40d181f3260613e454c4081a592001c206852707d226542de83e100323e543728013015206340be80c91f363c54717839b124e18245e885e1039606e203cc077000e149c1f48995014a0ee420685bd07c2006437286eb00222f848b7807903060adc068407987c22f8400385bd081a49640698b3f24c207da03bc0070a4e0fa420685bd07c2081c2f380770ca201e40a2817918fa13f203cc00707d216f42f386510a4e265405283b9081a00643728fe518fa25240894077802204c40c1944880eb001c29383e9132a02941dc85bd081a49641f2807900ea04b403b8183017227149f38b3f20b901d600385bd07d221cc2938995014a0ee403c840d07ca179c03a818327ea01de05680c480eb16f400383e9081a149c4ca80a5077201e42f383e524b22cfc23140178232043c040801700ee022c07581430306510403a40eb8116005c03b800503ee0204087811901a63d5c10b90c081a701ac00880d3019e06341938f9b15ce219a045c005002e07dc0878077063a080c0408119000e029405486c10116048c0c1818700ea110c06580eb111633ac085c88b13fe3072075ce0f05fe227205fc88b19cd01d60358011000a07dc34e81f5000e02941dc891110b203441cd81ad139239342848e271c0601d464e408b800a04640fa8007014a0ee400b81f7081a02a403b810f0d82514435c86ad00d6004c10180810b7a496459f86330116110c99f93e7017e212ca4188d50a123edc67340bf9ed63102045c06b0026002c00880d3086e06b41cd89c928ea219a03bc005002e07dc040810f023207d400380a5077210341f485bd00f60f9403b81d9073604b44888183000a043c040801703ee001c20683e90d1616f41f28c7700f6046403b81f5014a0ee40ec839f002b085c00a944101a501de003840d07d21a2c0fa80a5077202a435c801a801b0034488403382fa417431780708037001c1f485bd081a0f9492c9451003609b40d38f3d1945005e040810f000a046400380a501521784045801700ee050c0c18187288200cc7cd88ac80ef01ac089818d1f3601dc7cf944115ce3c24a3d40778d6a01dc08540178bc216f4003840d24b20fa41f2868b18ee3e4c0a1827d101a005c61d80d28117043c00285e10a8a020408c81f5000e02941dc840d015216f492c807b013a1b0437380bf0026022c99f93e7046e03ac09180cb036a076c8ab90ad183903ae406905d00d60044817884b10ae136c7078111290e04a2045c10f0c96001403d8007081a046405486c103ea02941dc8081017e155c35685bd24b21784406863307c201ac04e871d0a8a1a7488c839b0c122f440e588790282) (q (ReplayFast.packedGroup 6 0x446c488400f800a000403d800e803b001400080371d19006e0a2849701623b848a44019828a0034296801f008e000c1f48409150200642488c951fca2f9480c8443089e1acc3a28fb724ae080c0ed880d24c2062a00cc003001a14b4540807b000a007c0008031002e1d143ac925703c6003e77b800f2245005e001800500021d340f580ff204d005600680050002027c677401381520032008c033014a0032001c003000a000404f80ee801b00140154003802204ec001800d0d3a0014000807b0036004c00c8016802701ec00080050012005403d8001000a002400d80230026534c10493270e9e3efc7db8bdb1dda3f3464c85450756421492b847d03b604843698531153d004e40b8bc100263a1c03580b11f7e280c481401b83560574a17802c802f3b0477780dd00810036008813b01f20014000807b0012005c0068ec11d2232ac107801d1df500360a28001000a01ec00483e70a5a006ca6982090e963edc3de844306ba47dc006803925522d0475d401b8002001403d800907ce14b4637804f1d1a006c0ef8038802f01ec00080050012005c655802701b63bec2028001000a305c0a2805701ce382a00bc409002e02aa019c00501ad00c600280011c39005e0a2807b00020014004802307ce14b41d58017004e00c42488c9517ca110c3a28fb7210a013410480f303b6082a018c005000202bc746800500022f047478f4701ce1ec44e78ddc803700140008e7320d63a3200cc023000a000400c94d304121d2c3a78fb71f7e1ef47e68eb3014a100416f8c98803301fc01180050002018c7398e870802112484e82350f621edc7468f3f23c2377409384891116173c25b401381823a1a008c0050061000e00180110026006400280010046006c76080331dde08d4020c849024e238a019c00500020f9c9b0820f1c162a3477d401b80f60004002800900460294020801b0066534c104874b0e9e3edc7df87bd1f9a32645a28eb2806701ec000800500123a1c424812721bd006e03d80090066006c7df8203120609f495c4041800200141f39361008212441078983041239ca020c001000a003401c8e8d041207fa01cc005000200dca6982090e96021c3de8159263637b201bc005000239cc5468ddc8033004c0088003000a00040318d3b1a2a100400c8d2b014a30b45f391b11a661ec43dd840b1e3a1ef43a49223189a115422d923119b612243cb85b5007200dc2174039800a000461680211a2a10045988ba70772161c0548cff20c6495c0ab81dd02c100de1e68d068033001400083e726c2336c54690491a65004e008800300260294002800100f6002401b8019002b32ac7778e91002a46c200cc037014a01ec00080050012102400c842f079a00e42248fbf108e08244818123024e01746ee4039800a000464c8e8704123edc954847d153d006603d8001000a00241d5803900323efa01cce87264e3bb201bc0a500f600040028009081202ac1d5803719563a4478081e3008100de0028001284e110c7db80198412387200bcc6f264e329a009c0030022029400280011a76004c6958449003233fc61691a1004246c469b87b70f760eac79f8749210a03cc0cf8d3323c2336c244817b1a7e005c1ba814304fa072439940198152004200bd40f1a11004e2048005000202ac05280a9075630b467f91a11a6d00460018005000206ac0cc807f02d208247db8fbf0886509c0ae40038026001400080170006004429680190152006a019c001000a32647438ee71d66007608287c720d5006e01180050002006c00e8efb046a3b0200ec4490046427400280010f6e1eec79f904b14f200dc70f401b800a01ca00cc005000234ac69d8d331a7e345435080dc802b04143dd40138a0e00140008017000603e42968409022a02940098015001601ac21681930312063c0c083a5105200140008019003638342438e06802b04542838001000a005c00180f90a5a02940098409002a10ac0c98189031e06044e580b3090a006e00280010032383400d8f7b1c15006e22480231f6e006ca6c4019800a0004779801915b9006e35082091c3d006688d81c8802b000400280170006005488d80f90a5a06240c781c8802f149c0084015879e0f5c0028001000602cc008852d0152064c56e8f031a7e3bcca178e1e802734ac6168d3b1a6634fc2248021010900460d5819900fe054ca1540038df614c40d5819900fe000a006c03918b10016002800d013e001a006c005000e10342de807b001a004c00880190c86005405481f5002e166c02d80a28033004c008800d000a001c1f485bd00f6081c2f382030c8a005405481f5014a1684a4581cd01d219e448a809d29ce0344165810d1f2a048c0a28443017e00647df810b153900667078a350a12385a00ac0070a624cf488d81890199004e0068005000e10341f485bd00f60f9400986430d16005405481f500322dcc074828100a6016c0a1911b1f8e035200cc005000e00341f485bd081a0f9403d80130d1600540fa80a9014e005e00e81cc802b190c29685270a624cf4943828100ea0352009c00707d216f420683e5040e179c3228013015207d405285a1039a03a404e83b90dc2006a009c00707d216f4293853128aa16540ec400d800a16f4003840d24b20fa403d8017002a02a4293899515020034008801307c2) (ReplayFast.packedGroup 6 0x387c47e8fb724fe11f402840238056000c0628079003210342de9259004600cc47e8e2f0e7604942a2886b28a24412011c587000619a40654009801201dc013802b00ea112400185bd00560fa4206800d00d6031403c80230d3a022c2f64023801a000c062807900465034a6c812b0a12145c71394d70099000601580011745004e03b8009810a00242f98153007d0026015852d001a000c062807900b6006402285870111000e0158031005602940018035005e02f400480a70056004c0ca804a8027003402e802b0a5a0094011806107ce00a498d83fd08b2432c3df84430e9a1ecc8fb87410136004c2e69026800700ac052802f006a01040348243004a1cec7db90270a8a110c3a587bd007a00ac206802500da00d41f3802f001a14b40a292f50992509c8fa8bf9092600e498d8003006e021c0238117009e46ec1e1827f14262fa2027c79f1ed640aa001c493005614b400683e7000649247f580bb0d7603042cf81d8807300340368035005e00ac02b8039015e000c7f580630c6643cc0ed80c0807b01040128069204e1d4c281874b1f6e111422584430e7600ac00680770a5a00f4a13869d248a02d405c804f0dbe020a01ec02b0a5a090c1f391f7088600f2020c031005500d603f8026805f01fc015802f015a027c03c800900dd00be01580a5004a019c2c3802b001a14b40a2808f009e00bc01a8040805f0514015809f00f2019c05380b1016614b400683e700be49fc7db873b0e9e110c2a28fcd284e4bd4264802f23ee47d440286bb17d238ac041847d08e606749ea8125074225ca02fc2030b22017a047c02b013e01e400680251e8e1eec825906100ba023c70f909103e2080c2c8408f8056051429685870df600d60e2803480ff00ac018807f010b02a4015407f889200f601e8fb680eb0294012406b890a121c24483e500d60262033c02b0142019a037d327014500f605f803c80d3082401e4067801201e2021c0a5005500fe0138011802200fa00fc00d1c4d004600f8077018a01e42d980250806121c008401f894a00540128077018a01e401e803f07d2100c243801f0a1246c400894d90f7616c434e904b222100fe006805a805f14ac93d40258086024a00cc3e90a56005e35f80c8801b00340628079002e478442480c500f2049c04e4017801a005c00680190056009400680a900ce029a00cc03f003200bc1f387ff0152240c0b5402f804a003403f802e804b019c01f8019004a0f9c3ff805f02d50096006805500da0092033c03f23ae006201fc00d004d00660068019004d00c604f80788033003400c801780f2027c00b4019802e02a40068019017e05cc00b40198032003401e401980624b240068085002e02a403a801901c60274092804506c221b40c388a480634b240068085002e102c29180a900ea081402283610062124480c83e707ca2dcc88588e10b7e00fc0c3835d086a12fa01fc40b07ce12441f2806f018d00661f3840b034a02dc1a792d6802f00ac006c0970019003e01090ca801b0034252800e801b00340688661019e005c066841700d2006401f809521a61bcc31486190c4e005430980f68033006400a8067019a124429180d908aa02540b480e501a603da033c08f0125006600c806681a70fac0eb83128033090c07b80cd003103463be8014819f025c0c84049a17e36da00bc097002e00b6047808d012a50aa00bc0170092033c21a80cd0032114a00bc049019e005c0b885290f12033430f8095005a3ee200bd2dd012a00540b885290f12005c07b4049812a012407b40cf8a5205c48e080970029033604b8095000e03da028c0510e9d0136026809702c5010e04b80428197073456340c99bd2080c93f89830e9e0f7c7b292930bcd031e1f384910a3e260a062c09f005502ae1dc80aa81831b24a2d40bf841201d2032cdff01c1007600e80648093258400a40018002012205ec001117902ee0008b42817300045ab40b580022d4a059c00116a902c60008b58815f00045a540ad8002368a053c0011ae5028e0008d6c813b00046a0409b8002350a04cc0011a95021e0008b50810b00046ab40838002353a040c0011b4101ee0008da680f3000465940778002359203ac0011aa901ce0008d6080e300046ac40638002362202ec0011add016e0008d5e80af00046d440538002367a027c0011b5501360008dae809700046b440478002362a022c0011acd010e0008c30808300046dc403d8002358a01cc001169900de0008b4e806700045ad403180022cea017c001018d00560008014805b0aa41528299232a03f2015c001020d009e0008d5c803b081409b401b890a2f9200cc14507d6105c0b884910efa3f94810913f047a0a7400bc3eb00d2471200ac00f020d004e245811e802301843e491b0801f019c006800f02862cfc6ce8069133e05540a681650b6e4404058810307aa3ed45c0400f801a0834033400d811a0192001c003005d001610289d08007149c0214001801a0054008801f0006001400091b110923efc3dd812b0e92421492b80f303b6004c54a8e2d1c1d00360098011002a00140008e51000600341f48005028a00640078c950c723f94227803c801f000c00683e9000a14b400d8019028a007c0008059003a005c3a28759210a495c07981db03c62a54716800f1f6e156c22186111246))) (q (ReplayFast.packedGroup 4 0x1600983eb071a01541da800d028a01640048be1099e1b2c0d08005255e446c4fa81b3035a446c926803b0b5e04e2008c055004a00340b381990f8605da005c055004a003400580110f860062000c06500010016002801c80372f640004019800a387a009c02d000100460028168801700140ad4009811a0002002c0950001000e04b8001808600042c380c500f2070401280090006001400587bf2636003402e4003800a17cc0148003018a01e400085870b92002c3a287bf268636dc98d81dd0292007c1028fb70e76112c428400b8006031403c874d0f6649fc3a082030a8a07da004c0250022003403b80270056001400180c500f2006401483e90012017470f89c10f8614b400d87be8013016c00180c500f2001403e83ff005200042c380610b9211644e0800f00921efc3e2844b088a1d343d9881d204e030c3a04005800a00060008072800b01c400180050b7a00ac07a8f69001607f2002c071000a0004015800307d2102400680a5002201dc040805315020eac298807b0db60242002c00100e2000c015852d150201ca000c003002616f4015840d018a01e4004858707d2010c012800d0a5a051405480c9015600640a793090056000c0628079003210341f485bd01be00140118000800b031403c802f0a2201740028e26805f) (q (ReplayFast.packedGroup 2 0x600a8145000e0014000915d0239001e00380050269001e02a83bd0026001c006801a800b00540028443002600341c680070f9a01540128029001e11640994005828a004ca1c8055004a0024006838d0026001c3e6800507be12140058011003208140a781a0803300848138fb70e961d3c3de8fcd05bd) (ReplayFast.packedGroup 0 0xc009800d0076002400a83eb0002065c0cd852f002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38669 : (runProg 6 (evenMask 217) (s38669,get4 s38669 0) p38669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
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
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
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
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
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
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h56 h72 h74 h80 h82 h85 h98 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1040,Z5481,Z1040,Z1040⟩,⟨(R u37 Z1971 37),Z6628,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2850,Z7387,Z2850,Z2850⟩⟩,⟨⟨(R Z322 u8 8),Z4302,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1363 27),Z5737,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2242 44),Z6853,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3110 57),Z7673,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),(R (R Z4962 u56 56) u120 120),(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1514,Z6007,Z1514,Z1514⟩,⟨Z2432,Z6983,Z2432,Z2432⟩,⟨Z3268,Z7849,Z3268,Z3268⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5179 u56 56) u120 120),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6407 u21 21) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2644,Z7126,Z2644,Z2644⟩,Z3530⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3830,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1156,(R (R Z5538 u56 56) u120 120),Z1156,Z1156⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6720,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2935 121),(R (R Z7579 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u72 Z395 72),Z4506,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u91 Z1385 91),(R Z5771 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),Z6876,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,Z7770,Z3172,Z3172⟩⟩,⟨⟨Z670,(R Z5078 u36 36),Z670,Z670⟩,⟨Z1539,Z6077,Z1539,Z1539⟩,⟨Z2464,Z7014,Z2464,Z2464⟩,Z3297⟩,⟨⟨(R u82 Z910 82),(R (R Z5294 u56 56) u120 120),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1811,(R (R Z6437 u21 21) u85 85),Z1811,Z1811⟩,⟨Z2687,Z7159,Z2687,Z2687⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1200 u85 85),(R (R (R Z5613 u36 36) u56 56) u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2112,Z6746,Z2112,Z2112⟩,⟨(R u57 Z2955 57),(R (R Z7607 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z492 74),Z4594,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1422 91),(R (R Z5819 u56 56) u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2369,Z6897,Z2369,Z2369⟩,⟨Z3199,Z7794,Z3199,Z3199⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z5113,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨(R u27 Z1565 27),Z6128,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3341⟩,⟨⟨(R u27 Z938 27),(R Z5379 u36 36),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1880 37),Z6488,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2734 101),(R (R Z7323 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3645⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4110,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5671 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2211,(R (R Z6817 u21 21) u85 85),Z2211,Z2211⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7629 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4680 u56 56) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1498 u85 85),Z5954,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2403,(R (R Z6960 u21 21) u85 85),Z2403,Z2403⟩,⟨Z3239,Z7817,Z3239,Z3239⟩⟩,⟨⟨(R Z749 u16 16),Z5145,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1621,(R (R Z6242 u21 21) u85 85),Z1621,Z1621⟩,⟨(R Z2588 u98 98),(R (R Z7103 u21 21) u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3390⟩,⟨⟨Z1006,Z5443,Z1006,Z1006⟩,⟨(R u101 Z1902 101),Z6605,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2797,Z7350,Z2797,Z2797⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3792,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1111,Z5492,Z1111,Z1111⟩,⟨(R u101 Z1985 101),Z6676,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2855 u120 120),Z7392,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4354 u56 56) u120 120),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1372 27),(R (R Z5749 u56 56) u120 120),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2285 37),Z6858,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),Z7678,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z618,(R (R (R Z5017 u36 36) u56 56) u120 120),Z618,Z618⟩,⟨Z1518,Z6030,Z1518,Z1518⟩,⟨(R u44 Z2436 44),Z6990,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3276⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5189 u56 56) u120 120),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z6416 u21 21) u85 85),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2649,Z7140,Z2649,Z2649⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3839,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1169 u21 21),(R (R Z5568 u56 56) u120 120),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6726,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),(R (R Z7584 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z4554 u36 36),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u91 Z1390 91),(R (R (R Z5775 u36 36) u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,Z6880,Z2341,Z2341⟩,⟨Z3179,Z7774,Z3179,Z3179⟩⟩,⟨⟨Z681,Z5090,Z681,Z681⟩,⟨Z1545,Z6088,Z1545,Z1545⟩,⟨(R u80 Z2471 80),Z7024,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3306⟩,⟨⟨(R u82 Z916 82),(R (R Z5323 u56 56) u120 120),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1817,(R (R Z6442 u21 21) u85 85),Z1817,Z1817⟩,⟨(R Z2694 u120 120),Z7163,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3615⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3891,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1206,Z5625,Z1206,Z1206⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6771,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2976 121),(R (R Z7611 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4612,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1426 91),(R (R Z5848 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2377,(R (R Z6919 u21 21) u85 85),Z2377,Z2377⟩,⟨Z3203,Z7805,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z712 80),Z5120,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u91 Z1584 91),Z6138,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u34 Z2547 34),Z7060,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3359⟩,⟨⟨(R u27 Z954 27),(R (R Z5404 u56 56) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z6569,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2753,(R (R Z7328 u21 21) u85 85),Z2753,Z2753⟩,Z3661⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4158,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5703 u56 56) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2220 u108 108),Z6824,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u44 Z3069 44),Z7652,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4714 u56 56) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1502,(R (R Z5977 u21 21) u85 85),Z1502,Z1502⟩,⟨Z2408,(R (R Z6966 u21 21) u85 85),Z2408,Z2408⟩,⟨Z3247,Z7836,Z3247,Z3247⟩⟩,⟨⟨(R u80 Z754 80),(R (R (R Z5153 u36 36) u56 56) u120 120),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1632 u16 16),Z6269,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2618,Z7109,Z2618,Z2618⟩,Z3452⟩,⟨⟨(R u82 Z1016 82),(R Z5454 u36 36),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1934 101),Z6610,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2801 u120 120),Z7365,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1134 82),(R (R Z5505 u56 56) u120 120),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1996 101),Z6689,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2918 57),(R (R Z7569 u21 21) u85 85),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u72 Z385 72),Z4422,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u27 Z1377 27),(R Z5754 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),Z6862,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3142 121),Z7685,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z639,Z5022,Z639,Z639⟩,⟨Z1522,(R (R Z6052 u21 21) u85 85),Z1522,Z1522⟩,⟨(R u44 Z2441 44),Z7005,(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R Z3285 u56 56)⟩,⟨⟨(R u80 Z822 80),Z5214,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6420 u21 21) u85 85),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R Z2672 u36 36) u56 56),Z7144,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1184,Z5587,Z1184,Z1184⟩,⟨(R u57 Z2067 57),(R (R Z6735 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2944 121),(R (R Z7597 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4562 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1395 27),(R (R (R Z5783 u36 36) u56 56) u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),Z6885,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3188,Z7784,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z699 80),(R (R Z5098 u56 56) u120 120),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1550,Z6095,Z1550,Z1550⟩,⟨(R u80 Z2481 80),Z7028,(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u82 Z924 82),(R Z5363 u36 36),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1863,Z6460,Z1863,Z1863⟩,⟨Z2700,Z7167,Z2700,Z2700⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4084 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5647 u56 56) u120 120),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u74 Z2162 74),(R (R Z6807 u21 21) u85 85),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2980 121),(R (R Z7621 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4640,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1430 91),Z5852,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2381,Z6924,Z2381,Z2381⟩,⟨Z3207,Z7809,Z3207,Z3207⟩⟩,⟨⟨(R u74 Z716 74),Z5127,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1592 91),Z6156,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2563 u18 18),Z7066,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3376⟩,⟨⟨(R u91 Z977 91),Z5417,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1893 101),Z6577,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7334,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4178,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1307,(R Z5714 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2226 44),Z6830,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3096,Z7657,Z3096,Z3096⟩⟩,⟨⟨Z560,Z4724,Z560,Z560⟩,⟨Z1506,Z5984,Z1506,Z1506⟩,⟨Z2418,(R (R Z6970 u21 21) u85 85),Z2418,Z2418⟩,⟨Z3258,Z7841,Z3258,Z3258⟩⟩,⟨⟨(R u80 Z759 80),Z5158,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1644 80),Z6289,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2627,Z7114,Z2627,Z2627⟩,Z3477⟩,⟨⟨(R u82 Z1026 82),Z5462,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1957 u98 98),Z6618,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R Z2805 u120 120),Z7372,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1140 82),Z5509,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z2000 101),Z6713,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2931 121),(R (R Z7574 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4474 u36 36),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1381 91),(R Z5765 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),Z6872,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3150 121),Z7703,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z665,(R (R Z5038 u56 56) u120 120),Z665,Z665⟩,⟨Z1530,Z6066,Z1530,Z1530⟩,⟨Z2449,Z7010,Z2449,Z2449⟩,Z3291⟩,⟨⟨(R (R Z852 u18 18) u21 21),(R (R (R Z5273 u36 36) u56 56) u120 120),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1797,(R (R Z6429 u21 21) u85 85),Z1797,Z1797⟩,⟨Z2677,Z7149,Z2677,Z2677⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1196 u85 85),Z5596,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2100 121),Z6742,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2951 57),(R (R Z7602 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4578 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1401 27),Z5789,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,Z6892,Z2358,Z2358⟩,⟨Z3195,Z7788,Z3195,Z3195⟩⟩,⟨⟨(R u74 Z703 74),(R Z5105 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1554 27),(R (R Z6117 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2497 57),Z7033,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3321⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z5372,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6477,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 Z2712 37),Z7171,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3639⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4094,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u72 Z1235 72),Z5661,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2175 44),(R (R Z6813 u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7625 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4662,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1489,(R (R Z5869 u56 56) u120 120),Z1489,Z1489⟩,⟨Z2389,Z6929,Z2389,Z2389⟩,⟨Z3211,Z7813,Z3211,Z3211⟩⟩,⟨⟨Z739,Z5136,Z739,Z739⟩,⟨Z1603,Z6160,Z1603,Z1603⟩,⟨Z2578,(R (R Z7098 u21 21) u85 85),Z2578,Z2578⟩,Z3384⟩,⟨⟨Z985,(R Z5433 u36 36),Z985,Z985⟩,⟨(R u101 Z1897 101),Z6593,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2784,Z7339,Z2784,Z2784⟩,Z3691⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4278,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u74 Z1345 74),Z5725,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2233 44),Z6848,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3102 u108 108),Z7662,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4918,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1510,Z5998,Z1510,Z1510⟩,⟨Z2427,Z6977,Z2427,Z2427⟩,⟨Z3263,Z7845,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5174 u56 56) u120 120),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u80 Z1651 80),(R (R Z6402 u21 21) u85 85),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2636,Z7122,Z2636,Z2636⟩,Z3510⟩,⟨⟨(R u82 Z1030 82),(R (R (R Z5469 u36 36) u56 56) u120 120),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u37 Z1961 37),Z6623,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2830 u56 56),Z7376,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,Z5487,Z1095,Z1095⟩,⟨(R u37 Z1972 37),Z6670,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2852,Z7388,Z2852,Z2852⟩⟩,⟨⟨(R Z323 u8 8),Z4326,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1365 27),(R (R Z5739 u56 56) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6854,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z3111 57),Z7674,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4963,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1515,Z6009,Z1515,Z1515⟩,⟨Z2433,Z6986,Z2433,Z2433⟩,⟨Z3270,Z7852,Z3270,Z3270⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R Z5183 u56 56) u120 120),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6408 u21 21) u85 85),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2645,Z7127,Z2645,Z2645⟩,Z3536⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3833,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1158,(R Z5544 u36 36),Z1158,Z1158⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6722,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2936 121),(R (R Z7580 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4526,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u91 Z1387 91),(R Z5772 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,Z6877,Z2325,Z2325⟩,⟨Z3173,Z7771,Z3173,Z3173⟩⟩,⟨⟨Z671,Z5081,Z671,Z671⟩,⟨Z1542,Z6082,Z1542,Z1542⟩,⟨(R u80 Z2465 80),Z7015,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3300⟩,⟨⟨(R u82 Z911 82),Z5295,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1812,(R (R Z6438 u21 21) u85 85),Z1812,Z1812⟩,⟨Z2688,Z7160,Z2688,Z2688⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,(R Z5615 u36 36),Z1201,Z1201⟩,⟨Z2117,Z6747,Z2117,Z2117⟩,⟨(R u121 Z2973 121),(R (R Z7608 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4596,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1423 91),Z5820,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2371,Z6898,Z2371,Z2371⟩,⟨Z3200,Z7795,Z3200,Z3200⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z5115,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨(R u27 Z1570 27),Z6134,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2537,Z7056,Z2537,Z2537⟩,Z3351⟩,⟨⟨(R u27 Z941 27),(R (R Z5399 u56 56) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1881 37),Z6498,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2738 101),(R (R Z7324 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3647⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4112,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5689 u56 56) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2214,Z6820,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7630 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4696 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1499 u85 85),Z5955,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2404,(R (R Z6962 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3240,Z7833,Z3240,Z3240⟩⟩,⟨⟨(R u80 Z751 80),Z5146,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1629 u16 16),Z6245,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2594,(R (R Z7104 u21 21) u85 85),Z2594,Z2594⟩,Z3432⟩,⟨⟨Z1008,(R Z5444 u36 36),Z1008,Z1008⟩,⟨(R u101 Z1903 101),Z6606,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2798,Z7351,Z2798,Z2798⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1115,Z5493,Z1115,Z1115⟩,⟨(R u101 Z1986 101),Z6677,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2856 u120 120),Z7395,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z352,Z4358,Z352,Z352⟩,⟨(R u27 Z1373 27),Z5750,(R u27 Z1373 27),(R u27 Z1373 27)⟩,⟨(R u37 Z2291 37),Z6859,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),Z7679,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z619,(R Z5018 u36 36),Z619,Z619⟩,⟨Z1519,Z6032,Z1519,Z1519⟩,⟨Z2437,Z7001,Z2437,Z2437⟩,Z3277⟩,⟨⟨(R u80 Z819 80),Z5190,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z6417 u21 21) u85 85),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2651,Z7141,Z2651,Z2651⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3841,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1170 u21 21),Z5569,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u72 Z2052 72),Z6728,(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u121 Z2941 121),(R (R Z7585 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u72 Z402 72),(R Z4556 u36 36),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u91 Z1391 91),(R Z5776 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,Z6881,Z2342,Z2342⟩,⟨Z3180,Z7775,Z3180,Z3180⟩⟩,⟨⟨Z691,Z5091,Z691,Z691⟩,⟨Z1547,Z6090,Z1547,Z1547⟩,⟨Z2475,Z7025,Z2475,Z2475⟩,(R Z3311 u120 120)⟩,⟨⟨(R u82 Z918 82),Z5333,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1850,(R (R Z6445 u21 21) u85 85),Z1850,Z1850⟩,⟨(R Z2695 u120 120),Z7164,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4050,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1212,(R (R Z5634 u56 56) u120 120),Z1212,Z1212⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6773,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z2977 121),(R (R Z7618 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4622,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1427 91),(R (R Z5849 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2378,Z6920,Z2378,Z2378⟩,⟨Z3204,Z7806,Z3204,Z3204⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z5123 u56 56) u120 120),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u91 Z1586 91),Z6150,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u34 Z2553 34),Z7063,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3372⟩,⟨⟨(R u91 Z967 91),(R (R Z5408 u56 56) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),Z6570,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2758,(R (R Z7329 u21 21) u85 85),Z2758,Z2758⟩,Z3663⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4162,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5710 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2221 u108 108),Z6825,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3074,Z7654,Z3074,Z3074⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4716 u56 56) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1503,(R (R Z5978 u21 21) u85 85),Z1503,Z1503⟩,⟨Z2411,(R (R Z6967 u21 21) u85 85),Z2411,Z2411⟩,⟨Z3251,Z7837,Z3251,Z3251⟩⟩,⟨⟨(R u80 Z755 80),(R Z5154 u36 36),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1635 80),Z6273,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2621,Z7110,Z2621,Z2621⟩,Z3460⟩,⟨⟨(R u82 Z1018 82),Z5457,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1939 101),Z6611,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2802 u120 120),Z7367,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3814,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1136,Z5506,Z1136,Z1136⟩,⟨(R u101 Z1997 101),Z6691,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2925 57),(R (R Z7570 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4454 u56 56) u120 120),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1378 91),(R (R (R Z5757 u36 36) u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),Z6869,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3143 121),Z7699,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z640,Z5026,Z640,Z640⟩,⟨Z1525,Z6056,Z1525,Z1525⟩,⟨Z2443,Z7006,Z2443,Z2443⟩,(R Z3288 u56 56)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5215,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6425 u21 21) u85 85),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7146,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R Z5588 u36 36),Z1193,Z1193⟩,⟨(R u57 Z2070 57),Z6736,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2945 121),(R (R Z7599 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4564 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1396 27),(R (R (R Z5784 u36 36) u56 56) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2351 u38 38),(R (R Z6888 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3192,Z7785,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z700 80),Z5099,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1551,Z6096,Z1551,Z1551⟩,⟨(R Z2482 u108 108),Z7029,(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u82 Z927 82),Z5366,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R Z1865 u98 98) u108 108),Z6464,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u37 Z2703 37),Z7168,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3633⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4086,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u72 Z1230 72),(R (R Z5648 u56 56) u120 120),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6809 u21 21) u85 85),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2982 121),(R (R Z7622 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4654,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1446,(R (R Z5853 u56 56) u120 120),Z1446,Z1446⟩,⟨Z2382,Z6926,Z2382,Z2382⟩,⟨Z3208,Z7810,Z3208,Z3208⟩⟩,⟨⟨Z717,(R Z5128 u36 36),Z717,Z717⟩,⟨(R u91 Z1596 91),Z6157,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2568,Z7067,Z2568,Z2568⟩,Z3378⟩,⟨⟨(R u91 Z979 91),(R (R Z5427 u56 56) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1894 101),Z6580,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7335,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4180,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1330 u10 10),(R Z5715 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2227 44),Z6833,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R Z3099 u108 108),Z7658,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z565,(R Z4911 u36 36),Z565,Z565⟩,⟨Z1507,Z5994,Z1507,Z1507⟩,⟨Z2420,Z6973,Z2420,Z2420⟩,⟨Z3259,Z7842,Z3259,Z3259⟩⟩,⟨⟨(R u80 Z760 80),Z5165,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1646 80),Z6290,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2630,Z7115,Z2630,Z2630⟩,Z3479⟩,⟨⟨(R u82 Z1027 82),Z5463,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1958,Z6620,Z1958,Z1958⟩,⟨Z2806,Z7373,Z2806,Z2806⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1145 u85 85),Z5519,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2009,Z6715,Z2009,Z2009⟩,⟨(R u121 Z2932 121),(R (R Z7575 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u72 Z391 72),Z4486,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 Z1382 91),(R Z5766 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),Z6873,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3155,Z7721,Z3155,Z3155⟩⟩,⟨⟨Z666,Z5039,Z666,Z666⟩,⟨Z1533,Z6068,Z1533,Z1533⟩,⟨(R u44 Z2452 44),Z7011,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3293⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z5276 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1799,(R (R Z6434 u21 21) u85 85),Z1799,Z1799⟩,⟨Z2681,Z7150,Z2681,Z2681⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1197 u85 85),Z5601,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2102 121),Z6743,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2952 57),(R (R Z7603 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4586 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1402 27),Z5793,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2361,Z6893,Z2361,Z2361⟩,⟨Z3196,Z7789,Z3196,Z3196⟩⟩,⟨⟨(R u74 Z704 74),Z5108,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1558 27),(R (R Z6118 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z7034,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3322⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z5376 u36 36),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R Z1869 u108 108),Z6479,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u37 Z2714 37),Z7172,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3641⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4096,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1238,(R Z5665 u36 36),Z1238,Z1238⟩,⟨(R u44 Z2179 44),(R (R Z6814 u21 21) u85 85),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7626 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z524 27),Z4664,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1494 u85 85),(R (R Z5870 u56 56) u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2392,Z6930,Z2392,Z2392⟩,⟨Z3219,Z7814,Z3219,Z3219⟩⟩,⟨⟨Z742,(R Z5138 u36 36),Z742,Z742⟩,⟨Z1606,Z6166,Z1606,Z1606⟩,⟨(R u82 Z2580 82),(R (R Z7099 u21 21) u85 85),(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3385⟩,⟨⟨Z989,Z5436,Z989,Z989⟩,⟨(R u101 Z1898 101),Z6595,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2786,Z7340,Z2786,Z2786⟩,Z3692⟩⟩,⟨⟨⟨Z300,Z4286,Z300,Z300⟩,⟨(R u82 (R u74 Z1347 74) 82),(R (R Z5734 u56 56) u120 120),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u44 Z2235 44),Z6850,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3103 u108 108),Z7663,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),(R (R Z4948 u56 56) u120 120),(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1511,Z5999,Z1511,Z1511⟩,⟨Z2429,Z6978,Z2429,Z2429⟩,⟨Z3264,Z7846,Z3264,Z3264⟩⟩,⟨⟨(R u80 Z806 80),Z5175,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1652 80),(R (R Z6404 u21 21) u85 85),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2639,Z7123,Z2639,Z2639⟩,Z3512⟩,⟨⟨(R u82 Z1031 82),(R Z5470 u36 36),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u37 Z1962 37),Z6625,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2831 u56 56),Z7383,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1109,(R (R Z5490 u56 56) u120 120),Z1109,Z1109⟩,⟨(R u37 Z1973 37),Z6671,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2853 u120 120),Z7389,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4330 u36 36),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1367 27),(R (R Z5747 u56 56) u120 120),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2276,Z6855,Z2276,Z2276⟩,⟨(R u57 Z3112 57),Z7675,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z605 74),(R Z5013 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1516,Z6011,Z1516,Z1516⟩,⟨Z2434,Z6988,Z2434,Z2434⟩,Z3271⟩,⟨⟨(R u80 Z815 80),(R (R Z5187 u56 56) u120 120),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R Z6413 u21 21) u85 85),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2646,Z7137,Z2646,Z2646⟩,Z3543⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,⟨Z1167,(R (R (R Z5547 u36 36) u56 56) u120 120),Z1167,Z1167⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6723,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2937 121),(R (R Z7582 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4538 u56 56) u120 120),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1388 91),(R Z5773 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,Z6878,Z2329,Z2329⟩,⟨Z3174,Z7772,Z3174,Z3174⟩⟩,⟨⟨Z679,(R (R Z5084 u56 56) u120 120),Z679,Z679⟩,⟨Z1543,Z6084,Z1543,Z1543⟩,⟨Z2469,Z7022,Z2469,Z2469⟩,Z3302⟩,⟨⟨(R u82 Z913 82),Z5296,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1813,(R (R Z6439 u21 21) u85 85),Z1813,Z1813⟩,⟨Z2689,Z7161,Z2689,Z2689⟩,Z3613⟩⟩,⟨⟨⟨Z139,Z3888,Z139,Z139⟩,⟨Z1202,(R Z5616 u36 36),Z1202,Z1202⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R Z6766 u21 21) u85 85),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z2974 121),(R (R Z7609 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4608 u56 56) u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1424 91),(R (R Z5843 u56 56) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2374,Z6899,Z2374,Z2374⟩,⟨Z3201,Z7803,Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z5116,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨(R u27 Z1572 27),Z6136,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,Z7057,Z2541,Z2541⟩,Z3352⟩,⟨⟨(R u27 Z944 27),Z5401,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u37 Z1885 37),Z6500,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),(R (R Z7326 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3649⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4150 u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5691,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2217 u108 108),Z6821,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7631 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4710 u56 56) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1500,Z5956,Z1500,Z1500⟩,⟨Z2406,(R (R Z6963 u21 21) u85 85),Z2406,Z2406⟩,⟨Z3245,Z7834,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z752 80),(R Z5148 u36 36),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1630 u16 16),Z6249,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2600,(R (R Z7105 u21 21) u85 85),Z2600,Z2600⟩,Z3433⟩,⟨⟨(R Z1011 u18 18),(R (R Z5450 u56 56) u120 120),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1904 101),Z6607,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2799,Z7362,Z2799,Z2799⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1117 u18 18) u21 21),(R (R Z5503 u56 56) u120 120),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z1987 101),Z6680,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2857 u120 120),Z7396,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4406 u56 56) u120 120),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1375 27),Z5751,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u37 Z2294 37),Z6860,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3137 121),Z7680,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z621,(R Z5020 u36 36),Z621,Z621⟩,⟨Z1520,(R (R Z6049 u21 21) u85 85),Z1520,Z1520⟩,⟨Z2438,Z7003,Z2438,Z2438⟩,Z3280⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5191,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1765,(R (R Z6418 u21 21) u85 85),Z1765,Z1765⟩,⟨Z2656,Z7142,Z2656,Z2656⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,(R (R Z5581 u56 56) u120 120),Z1181,Z1181⟩,⟨(R u72 Z2055 72),Z6729,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2942 121),(R (R Z7586 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z406,(R Z4558 u36 36),Z406,Z406⟩,⟨(R u91 Z1392 91),(R (R (R Z5779 u36 36) u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2345,Z6882,Z2345,Z2345⟩,⟨Z3186,Z7782,Z3186,Z3186⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z5092 u36 36),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨Z1548,Z6092,Z1548,Z1548⟩,⟨(R u80 Z2476 80),Z7026,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u82 Z920 82),Z5340,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1851,(R (R Z6448 u21 21) u85 85),Z1851,Z1851⟩,⟨(R Z2696 u120 120),Z7165,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4062,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5635,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u34 Z2134 34),Z6776,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2978 121),(R (R Z7619 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4624,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1428 91),Z5850,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2379,Z6921,Z2379,Z2379⟩,⟨Z3205,Z7807,Z3205,Z3205⟩⟩,⟨⟨(R u74 Z714 74),Z5124,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1590 91),Z6152,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u34 Z2555 34),Z7064,(R u34 Z2555 34),(R u34 Z2555 34)⟩,Z3373⟩,⟨⟨(R u91 Z971 91),(R (R Z5412 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),Z6571,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2760,(R (R Z7330 u21 21) u85 85),Z2760,Z2760⟩,Z3665⟩⟩,⟨⟨⟨Z247,(R (R Z4174 u56 56) u120 120),Z247,Z247⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5711 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,Z6826,Z2222,Z2222⟩,⟨Z3089,Z7655,Z3089,Z3089⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4718 u56 56) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1504,(R (R Z5979 u21 21) u85 85),Z1504,Z1504⟩,⟨Z2412,(R (R Z6968 u21 21) u85 85),Z2412,Z2412⟩,⟨Z3252,Z7838,Z3252,Z3252⟩⟩,⟨⟨(R u80 Z757 80),(R Z5155 u36 36),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1640 80),Z6281,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2623,Z7112,Z2623,Z2623⟩,Z3463⟩,⟨⟨(R u82 Z1019 82),(R (R Z5460 u56 56) u120 120),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1940 101),Z6612,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2803 u120 120),Z7368,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1138 82),Z5507,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1998 101),Z6692,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2929 57),(R (R Z7572 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R Z4456 u56 56) u120 120),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u91 Z1379 91),(R Z5760 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),Z6870,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3144 121),Z7701,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z642,Z5029,Z642,Z642⟩,⟨Z1526,Z6058,Z1526,Z1526⟩,⟨(R u44 Z2446 44),Z7007,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3289 u56 56)⟩,⟨⟨(R u80 Z826 80),Z5221,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z6426 u21 21) u85 85),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2675,Z7147,Z2675,Z2675⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1194,Z5591,Z1194,Z1194⟩,⟨(R u121 Z2093 121),Z6737,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),(R (R Z7600 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4574 u36 36) u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1399 27),(R (R (R Z5785 u36 36) u56 56) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2353 u38 38),Z6889,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3193,Z7786,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z701 80),Z5100,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1552,Z6098,Z1552,Z1552⟩,⟨(R u57 Z2490 57),Z7030,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3317⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R (R Z5369 u56 56) u120 120),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R (R Z1866 u98 98) u108 108),Z6469,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u37 Z2706 37),Z7169,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3635⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4088,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1232,Z5656,Z1232,Z1232⟩,⟨Z2170,(R (R Z6810 u21 21) u85 85),Z2170,Z2170⟩,⟨Z2998,(R (R Z7623 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z4658 u56 56) u120 120),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1470,(R (R Z5857 u56 56) u120 120),Z1470,Z1470⟩,⟨Z2385,Z6927,Z2385,Z2385⟩,⟨Z3209,Z7811,Z3209,Z3209⟩⟩,⟨⟨Z724,Z5131,Z724,Z724⟩,⟨(R u91 Z1597 91),Z6158,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2571 82),(R (R Z7095 u21 21) u85 85),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3380⟩,⟨⟨(R u91 Z980 91),Z5431,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1895 101),Z6584,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7337,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3689⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4184,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z5716 u36 36),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 Z2229 44),Z6836,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3100,Z7659,Z3100,Z3100⟩⟩,⟨⟨(R u44 Z574 44),Z4914,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1508,Z5996,Z1508,Z1508⟩,⟨Z2421,Z6974,Z2421,Z2421⟩,⟨Z3260,Z7843,Z3260,Z3260⟩⟩,⟨⟨Z768,(R (R Z5168 u56 56) u120 120),Z768,Z768⟩,⟨(R u80 Z1648 80),Z6292,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2632,Z7116,Z2632,Z2632⟩,Z3508⟩,⟨⟨(R u82 Z1028 82),(R Z5464 u36 36),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u37 Z1959 37),Z6621,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2827 u56 56),Z7374,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3824,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1148,(R (R Z5528 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2011,(R (R Z6718 u21 21) u85 85),Z2011,Z2011⟩,⟨(R u121 Z2933 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z4498 u56 56) u120 120),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u91 Z1383 91),(R Z5767 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),Z6874,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3158,Z7724,Z3158,Z3158⟩⟩,⟨⟨Z668,(R (R Z5069 u56 56) u120 120),Z668,Z668⟩,⟨Z1535,Z6070,Z1535,Z1535⟩,⟨(R Z2459 u16 16),Z7012,(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3294⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5278,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1800,(R (R Z6435 u21 21) u85 85),Z1800,Z1800⟩,⟨Z2682,Z7151,Z2682,Z2682⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u85 85),(R (R Z5604 u56 56) u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2106 121),Z6744,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),(R (R Z7604 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4588 u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1403 27),(R (R Z5798 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,Z6895,Z2367,Z2367⟩,⟨Z3197,Z7790,Z3197,Z3197⟩⟩,⟨⟨Z706,(R (R Z5111 u56 56) u120 120),Z706,Z706⟩,⟨(R u27 Z1559 27),(R (R Z6120 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),Z7035,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3326⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z5377 u36 36),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R (R Z1870 u98 98) u108 108),Z6480,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u101 Z2729 101),(R (R Z7320 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3642⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4102,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u72 Z1244 72),(R (R (R Z5668 u36 36) u56 56) u120 120),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2207,(R (R Z6815 u21 21) u85 85),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7627 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4668,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1495 u85 85),(R (R Z5871 u56 56) u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2398,Z6931,Z2398,Z2398⟩,⟨Z3234,Z7815,Z3234,Z3234⟩⟩,⟨⟨Z744,Z5141,Z744,Z744⟩,⟨Z1608,Z6168,Z1608,Z1608⟩,⟨(R u82 Z2582 82),(R (R Z7101 u21 21) u85 85),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3386⟩,⟨⟨Z995,(R (R Z5439 u56 56) u120 120),Z995,Z995⟩,⟨(R u101 Z1899 101),Z6598,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2788,Z7341,Z2788,Z2788⟩,Z3694⟩⟩,⟨⟨⟨Z318,(R (R Z4298 u56 56) u120 120),Z318,Z318⟩,⟨(R u82 (R u74 Z1350 74) 82),Z5735,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u44 Z2236 44),Z6851,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3105,Z7664,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z593 74),Z4957,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1512,Z6000,Z1512,Z1512⟩,⟨Z2430,Z6979,Z2430,Z2430⟩,⟨Z3265,Z7847,Z3265,Z3265⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5176,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1654,(R (R Z6405 u21 21) u85 85),Z1654,Z1654⟩,⟨Z2641,Z7124,Z2641,Z2641⟩,Z3515⟩,⟨⟨Z1034,Z5474,Z1034,Z1034⟩,⟨(R u37 Z1969 37),Z6626,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2847,Z7384,Z2847,Z2847⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1110,Z5491,Z1110,Z1110⟩,⟨(R u37 Z1974 37),Z6672,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2854 u120 120),Z7390,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z4342,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1369 27),(R (R Z5748 u56 56) u120 120),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2278 37),Z6857,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3117 57),Z7676,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 Z608 80),(R Z5014 u36 36),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1517,Z6020,Z1517,Z1517⟩,⟨Z2435,Z6989,Z2435,Z2435⟩,Z3274⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5188 u56 56) u120 120),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R Z6414 u21 21) u85 85),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2647,Z7139,Z2647,Z2647⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3837,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1168,(R Z5550 u36 36),Z1168,Z1168⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6725,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2939 121),(R (R Z7583 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u72 Z398 72),(R (R Z4540 u56 56) u120 120),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u91 Z1389 91),(R Z5774 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2336,Z6879,Z2336,Z2336⟩,⟨Z3178,Z7773,Z3178,Z3178⟩⟩,⟨⟨Z680,Z5089,Z680,Z680⟩,⟨Z1544,Z6085,Z1544,Z1544⟩,⟨(R u80 Z2470 80),Z7023,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3303⟩,⟨⟨(R u82 Z914 82),Z5297,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1814,(R (R Z6441 u21 21) u85 85),Z1814,Z1814⟩,⟨Z2693,Z7162,Z2693,Z2693⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3890,Z141,Z141⟩,⟨Z1203,Z5618,Z1203,Z1203⟩,⟨(R u34 Z2122 34),Z6767,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2975 121),(R (R Z7610 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4610,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1425 91),(R (R Z5847 u56 56) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2376,Z6900,Z2376,Z2376⟩,⟨Z3202,Z7804,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z711 80),(R Z5117 u36 36),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1580 91),Z6137,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u34 Z2544 34),Z7059,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3353⟩,⟨⟨(R u27 Z945 27),Z5402,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6509,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R Z2748 u85 85),(R (R Z7327 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3651⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4154,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5702 u56 56) u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2219 u108 108),Z6823,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3052,(R (R Z7632 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4712 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1501,Z5965,Z1501,Z1501⟩,⟨Z2407,(R (R Z6965 u21 21) u85 85),Z2407,Z2407⟩,⟨Z3246,Z7835,Z3246,Z3246⟩⟩,⟨⟨(R u80 Z753 80),(R Z5150 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1631 u16 16),Z6262,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2616,(R (R Z7106 u21 21) u85 85),Z2616,Z2616⟩,Z3441⟩,⟨⟨(R Z1013 u18 18),Z5452,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1933 101),Z6609,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2800 u120 120),Z7364,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1132 82),(R (R Z5504 u56 56) u120 120),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1995 101),Z6688,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2858,(R (R Z7567 u21 21) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4408 u56 56) u120 120),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1376 27),Z5752,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u37 Z2296 37),Z6861,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3138 121),Z7683,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z622,Z5021,Z622,Z622⟩,⟨Z1521,(R (R Z6050 u21 21) u85 85),Z1521,Z1521⟩,⟨(R u44 Z2440 44),Z7004,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3283⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5192,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z6419 u21 21) u85 85),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2662,Z7143,Z2662,Z2662⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1183,(R (R Z5582 u56 56) u120 120),Z1183,Z1183⟩,⟨(R Z2058 u120 120),Z6730,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2943 121),(R (R Z7587 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4560 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1393 91),(R Z5780 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,Z6883,Z2348,Z2348⟩,⟨Z3187,Z7783,Z3187,Z3187⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z5095,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1549,Z6094,Z1549,Z1549⟩,⟨(R u80 Z2477 80),Z7027,(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u82 Z922 82),Z5350,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1854,Z6458,Z1854,Z1854⟩,⟨(R Z2699 u120 120),Z7166,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4082 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5636,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u74 Z2150 74),(R (R Z6806 u21 21) u85 85),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2979 121),(R (R Z7620 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z4636 u56 56) u120 120),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1429 91),Z5851,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2380,Z6923,Z2380,Z2380⟩,⟨Z3206,Z7808,Z3206,Z3206⟩⟩,⟨⟨(R u74 Z715 74),Z5125,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1591 91),Z6154,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u34 Z2558 34),Z7065,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3375⟩,⟨⟨(R u91 Z973 91),Z5415,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),Z6572,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2762,(R (R Z7331 u21 21) u85 85),Z2762,Z2762⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4176 u56 56) u120 120),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z5713 u36 36) u56 56) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2224 44),Z6827,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3093,Z7656,Z3093,Z3093⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4720 u56 56) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1505,(R (R Z5980 u21 21) u85 85),Z1505,Z1505⟩,⟨Z2414,(R (R Z6969 u21 21) u85 85),Z2414,Z2414⟩,⟨Z3257,Z7840,Z3257,Z3257⟩⟩,⟨⟨(R u80 Z758 80),(R Z5156 u36 36),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1642 80),Z6283,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2626,Z7113,Z2626,Z2626⟩,Z3465⟩,⟨⟨Z1025,Z5461,Z1025,Z1025⟩,⟨(R u101 Z1941 101),Z6616,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2804,Z7371,Z2804,Z2804⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1139 82),Z5508,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1999 101),Z6704,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2930 121),(R (R Z7573 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4470,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1380 91),(R Z5761 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),Z6871,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3149 121),Z7702,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z643,Z5033,Z643,Z643⟩,⟨Z1527,Z6065,Z1527,Z1527⟩,⟨(R u44 Z2447 44),Z7008,(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R Z3290 u56 56)⟩,⟨⟨Z830,(R Z5270 u36 36),Z830,Z830⟩,⟨(R Z1791 u33 33),(R (R Z6427 u21 21) u85 85),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2676,Z7148,Z2676,Z2676⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1195 u85 85),(R (R Z5594 u56 56) u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2096 121),Z6740,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),(R (R Z7601 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4576 u36 36) u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1400 27),(R Z5787 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2354 u38 38),Z6890,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3194,Z7787,Z3194,Z3194⟩⟩,⟨⟨(R u74 Z702 74),Z5104,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1553,Z6100,Z1553,Z1553⟩,⟨(R u57 Z2493 57),Z7032,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3319⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z5370,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1867 u98 98),Z6472,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u37 Z2708 37),Z7170,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3637⟩⟩,⟨⟨⟨Z175,Z4092,Z175,Z175⟩,⟨(R u72 Z1233 72),(R (R Z5659 u56 56) u120 120),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2172 44),(R (R Z6812 u21 21) u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7624 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4660 u56 56) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1476,(R (R Z5863 u56 56) u120 120),Z1476,Z1476⟩,⟨Z2388,Z6928,Z2388,Z2388⟩,⟨Z3210,Z7812,Z3210,Z3210⟩⟩,⟨⟨Z738,(R (R Z5134 u56 56) u120 120),Z738,Z738⟩,⟨(R u91 Z1598 91),Z6159,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2574 82),(R (R Z7096 u21 21) u85 85),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3382⟩,⟨⟨(R u91 Z982 91),Z5432,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1896 101),Z6588,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7338,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3690⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z4240 u56 56) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u82 Z1344 82),Z5718,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u44 Z2230 44),Z6837,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3101 u108 108),Z7661,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4917 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1509,Z5997,Z1509,Z1509⟩,⟨Z2424,Z6976,Z2424,Z2424⟩,⟨Z3262,Z7844,Z3262,Z3262⟩⟩,⟨⟨Z770,Z5172,Z770,Z770⟩,⟨(R u80 Z1649 80),(R (R Z6401 u21 21) u85 85),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2633,Z7119,Z2633,Z2633⟩,Z3509⟩,⟨⟨(R u82 Z1029 82),(R Z5465 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1960 37),Z6622,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2829 u56 56),Z7375,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,Z5535,Z1154,Z1154⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6719,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),(R (R Z7577 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4500 u56 56) u120 120),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1384 91),(R (R (R Z5770 u36 36) u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),Z6875,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3160,Z7730,Z3160,Z3160⟩⟩,⟨⟨Z669,Z5077,Z669,Z669⟩,⟨Z1537,Z6072,Z1537,Z1537⟩,⟨Z2463,Z7013,Z2463,Z2463⟩,Z3296⟩,⟨⟨(R u65 Z872 65),Z5285,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1801,(R (R Z6436 u21 21) u85 85),Z1801,Z1801⟩,⟨Z2683,Z7158,Z2683,Z2683⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1199,Z5606,Z1199,Z1199⟩,⟨(R u121 Z2109 121),Z6745,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2954 57),(R (R Z7606 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4592,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1421 91),Z5799,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,Z6896,Z2368,Z2368⟩,⟨Z3198,Z7793,Z3198,Z3198⟩⟩,⟨⟨Z707,Z5112,Z707,Z707⟩,⟨(R u27 Z1560 27),Z6126,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2525 121),Z7036,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3327⟩,⟨⟨Z936,(R (R (R Z5378 u36 36) u56 56) u120 120),Z936,Z936⟩,⟨(R u37 Z1879 37),Z6484,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2732 101),(R (R Z7321 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3644⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4108 u56 56) u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1249 u120 120),(R Z5670 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2209,(R (R Z6816 u21 21) u85 85),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7628 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4678 u56 56) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1496,Z5953,Z1496,Z1496⟩,⟨Z2401,(R (R Z6959 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3236,Z7816,Z3236,Z3236⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5144 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1617,(R (R Z6241 u21 21) u85 85),Z1617,Z1617⟩,⟨(R u82 Z2585 82),(R (R Z7102 u21 21) u85 85),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3388⟩,⟨⟨Z996,Z5441,Z996,Z996⟩,⟨(R u101 Z1901 101),Z6600,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2796,Z7344,Z2796,Z2796⟩,Z3696⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4300 u56 56) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z5736,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u44 Z2239 44),Z6852,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3106 57),Z7665,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4959,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1513,Z6005,Z1513,Z1513⟩,⟨Z2431,Z6980,Z2431,Z2431⟩,⟨Z3267,Z7848,Z3267,Z3267⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5177,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6406 u21 21) u85 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2642,Z7125,Z2642,Z2642⟩,Z3527⟩,⟨⟨Z1035,Z5478,Z1035,Z1035⟩,⟨(R u37 Z1970 37),Z6627,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2849,Z7386,Z2849,Z2849⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38669 ok38669)
