import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s32132 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 57349) (lf 57349)) (node (lf 10625756950164884652056) (lf 837764099965665320) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341883) (lf 6493884492663606050824) (lf 8523341883) (lf 8523341883)) (node (lf 16175112393) (lf 8707655926492527198244) (lf 16175112393) (lf 16175112393))) (node (node (lf 22541666164743) (lf 3441023) (lf 22541666164743) (lf 22541666164743)) (node (lf 10920724719606218145800) (lf 806225706286743560) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486430125394151096454) (lf 8707800026287440527368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007219)) (node (node (lf 83418980840614172431630340) (lf 102265050841116) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751766697) (lf 1112497969141694478) (lf 106114751766697) (lf 106114751766697)) (node (lf 14027448463) (lf 7305604285601620901902) (lf 14027448463) (lf 14027448463)) (lf 16980549869)) (node (node (lf 8043492070650799079562) (lf 131954281152576) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 10737836064) (lf 12416622761) (lf 12416622761)) (node (lf 2056411) (lf 7674728321559367811092) (lf 2056411) (lf 2056411)) (lf 3277083))) (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 9371783751342576058408) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 78074452492296) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1941613) (lf 107763951239216) (lf 1941613) (lf 1941613))) (node (node (lf 900812294652502148) (lf 13423370312) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416524425) (lf 1062947927477813256) (lf 12416524425) (lf 12416524425)) (node (lf 13490512009) (lf 6493947545257412608012) (lf 13490512009) (lf 13490512009)) (lf 8389566549)) (node (node (lf 1677910035) (lf 10603986974) (lf 1677910035) (lf 1677910035)) (node (lf 1482805) (lf 846775146168942612) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 8707601871202370748430) (lf 5839167571) (lf 5839167571)) (lf 139654890127552)) (node (node (lf 88521223397525) (lf 7379400274593406222360) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221082) (lf 12013830180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6107619359) (lf 90170288537626) (lf 6107619359) (lf 6107619359)) (lf 3408169))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499043) (lf 1080962878159061044) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953526449) (lf 7674539163777948139528) (lf 12953526449) (lf 12953526449)) (node (lf 8855504637150434525356) (lf 129755526299716) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171471) (lf 756690508633669660) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 846775145632071692) (lf 130304812884109) (lf 130304812884109)) (node (lf 1486246157188972610) (lf 7674584201973245181964) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2023655)) (node (node (lf 31338296188949) (lf 12886310976) (lf 31338296188949) (lf 31338296188949)) (node (lf 466983) (lf 738675004706947098) (lf 466983) (lf 466983)) (node (lf 14295916741) (lf 108861181181966) (lf 14295916741) (lf 14295916741)) (lf 3424519)) (node (node (lf 103914386137229) (lf 6862945485923151052828) (lf 103914386137229) (lf 103914386137229)) (node (lf 11658630518499585720348) (lf 12616958003) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1876069) (lf 108861986488346) (lf 1876069) (lf 1876069)) (lf 3309873))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 6912548903) (lf 1080959575597514798) (lf 6912548903) (lf 6912548903)) (node (lf 97926681115941660810297348) (lf 90169080578056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1974481)) (node (node (lf 10403094675) (lf 1026927929504596020) (lf 10403094675) (lf 10403094675)) (node (lf 104465417232550) (lf 693632415926796302) (lf 104465417232550) (lf 104465417232550)) (node (lf 15906513101) (lf 108861046964236) (lf 15906513101) (lf 15906513101)) (lf 17114816731)) (node (node (lf 6789122479188201341064) (lf 105565196386356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2023615) (lf 16577151002) (lf 2023615) (lf 2023615)) (node (lf 14430150857) (lf 7674566191972782178324) (lf 14430150857) (lf 14430150857)) (lf 3244303)) (node (node (lf 105014166282383) (lf 963856090218020892) (lf 105014166282383) (lf 105014166282383)) (node (lf 103915996946589) (lf 1112518863621029958) (lf 103915996946589) (lf 103915996946589)) (node (lf 15906676901) (lf 7305757417884556427296) (lf 15906676901) (lf 15906676901)) (lf 3440961)))) (node (node (node (node (lf 155655) (lf 3342667) (lf 155655) (lf 155655)) (node (lf 10625756967207516209176) (lf 6641611585233067819048) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 8707493781512778776584) (lf 12953575599) (lf 12953575599)) (node (lf 131956832239816) (lf 8707745998485074772004) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 9740205152082650513412) (lf 10469531676) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318121824393) (lf 1112477078017802248) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453701) (lf 6493893502061884063756) (lf 44535120453701) (lf 44535120453701)) (lf 2056403)) (node (node (lf 99516339658901) (lf 10469769244) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080969475564880044) (lf 1112518859862933518) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843434569) (lf 6051252710184853962766) (lf 62127843434569) (lf 62127843434569)) (lf 16980484285)) (node (node (lf 1286173) (lf 125357748158536) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 806241101328810020) (lf 12416524441) (lf 12416524441)) (node (lf 16980287645) (lf 8707754996888236507156) (lf 16980287645) (lf 16980287645)) (lf 3440927))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 1017911383462019235) (lf 900812290893873192) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115691421873) (lf 6493920521460625080328) (lf 106115691421873) (lf 106115691421873)) (node (lf 1639371844329750628) (lf 8707800048277673082928) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1155085) (lf 1597536) (lf 1155085) (lf 1155085)) (node (lf 163834346553390) (lf 12013600776) (lf 163834346553390) (lf 163834346553390)) (node (lf 114912455598217) (lf 84671790792716) (lf 114912455598217) (lf 114912455598217)) (lf 16980549861)) (node (node (lf 10671562903) (lf 138549069316126) (lf 10671562903) (lf 10671562903)) (node (lf 93091568025198314593337364) (lf 936847138716516372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 7674638246268285353998) (lf 14430150867) (lf 14430150867)) (lf 16913400000)) (node (node (lf 86322065875085) (lf 8412471985918548705304) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 1112496871911751728) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12913153246644708950046) (lf 7674638252865355120666) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3522857))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 125905692598437) (lf 1080966176693944378) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 6493974564656153624584) (lf 565315) (lf 565315)) (node (lf 1974385) (lf 129756331606096) (lf 1974385) (lf 1974385))) (node (node (lf 9961593105864873598982) (lf 900827138327379996) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1062952877965025420) (lf 936847138179645452) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925325) (lf 7305703363693911605260) (lf 1925325) (lf 1925325)) (lf 206716307161144)) (node (node (lf 10330428900450345598984) (lf 16107536496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516135) (lf 806241100657721370) (lf 516135) (lf 516135)) (node (lf 1745045) (lf 6051225691885624573972) (lf 1745045) (lf 1745045)) (lf 3227913)) (node (node (lf 6936696433977169445004) (lf 837764099160358940) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557187765) (lf 936856486645727300) (lf 106115557187765) (lf 106115557187765)) (node (lf 64328745918501) (lf 6493992592248802672672) (lf 64328745918501) (lf 64328745918501)) (lf 3408183))) (node (node (node (lf 79187223900077411688054791) (lf 3473785) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15503515811) (lf 1135006070466150452) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 8707655911099364409352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 958547)) (node (node (lf 7748434236364146507923) (lf 85772107743256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 1112477078420455438) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 6051198666989325418510) (lf 13758931085) (lf 13758931085)) (lf 9372081034554964132026)) (node (node (lf 50031738740763) (lf 138550545711156) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361316282518) (lf 792721498770374688) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14363033800) (lf 7674584206371291693076) (lf 14363033800) (lf 14363033800)) (lf 3178773)) (node (node (lf 720663361889681550) (lf 1144000075715772444) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7084401006900703232156) (lf 16577511494) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079461) (lf 7674728328156437577760) (lf 134706081079461) (lf 134706081079461)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 106113677893785) (lf 6862999535715749363752) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 5903597689503081414664) (lf 12819325087) (lf 12819325087)) (node (lf 131956832010408) (lf 108862657576996) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 110511187370119) (lf 13087604776) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318121808009) (lf 1112485874110955528) (lf 97318121808009) (lf 97318121808009)) (node (lf 1477220814650114056) (lf 78074720927756) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1728691)) (node (node (lf 117110136348821) (lf 139648446742556) (lf 117110136348821) (lf 117110136348821)) (node (lf 434227) (lf 806229005626982420) (lf 434227) (lf 434227)) (node (lf 1513271053890756686) (lf 7305631307199385174030) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2089087)) (node (node (lf 15944730714125) (lf 14362083414) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124059) (lf 1112496871106445348) (lf 4094124059) (lf 4094124059)) (node (lf 138553096503452) (lf 129752305074196) (lf 138553096503452) (lf 138553096503452)) (lf 3326241))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 1144006672785539112) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575601) (lf 7674512142180183867400) (lf 12953575601) (lf 12953575601)) (node (lf 139104396091627) (lf 107764756545596) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 147336437276676) (lf 16107044931) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318390243469) (lf 1112470481216372748) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712329) (lf 7231844329804901122060) (lf 1712329) (lf 1712329)) (lf 16443547829)) (node (node (lf 10671546503) (lf 102265856147496) (lf 10671546503) (lf 10671546503)) (node (lf 103915996881045) (lf 1062947928283119636) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 8707709957593427836942) (lf 14430134419) (lf 14430134419)) (lf 3252619)) (node (node (lf 10537361549) (lf 900814493675225112) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311931) (lf 1112503468981616688) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 8707709964190497603610) (lf 6913040483) (lf 6913040483)) (lf 3260715))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 1080973873275338824) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 7674566185375712411656) (lf 1614019) (lf 1614019)) (lf 202317723467824)) (node (node (lf 927837190347636870) (lf 85771236081692) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4228259887) (lf 12013633548) (lf 4228259887) (lf 4228259887)) (node (lf 1925327) (lf 7231970430594467725324) (lf 1925327) (lf 1925327)) (lf 8389615675)) (node (node (lf 88520954912905) (lf 102266258800686) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515687) (lf 882803943590625306) (lf 1515687) (lf 1515687)) (node (lf 16443416725) (lf 7674539170375017906196) (lf 16443416725) (lf 16443416725)) (lf 3178765)) (node (node (lf 2214846479) (lf 1080958479038808092) (lf 2214846479) (lf 2214846479)) (node (lf 139100906021045) (lf 13153894451) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676963) (lf 8707601881097975398432) (lf 15906676963) (lf 15906676963)) (lf 3522875))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 109959216627784) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 8707709954294892953608) (lf 56630687899719) (lf 56630687899719)) (lf 1007667)) (node (node (lf 46732801122323) (lf 102264782405656) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446953) (lf 792711603165724686) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695823) (lf 7305577264003856629774) (lf 1695823) (lf 1695823)) (lf 14020088513050675347516)) (node (node (lf 10404369013426501156891) (lf 131953878499386) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639541) (lf 1112496870838009888) (lf 8120639541) (lf 8120639541)) (node (lf 14362935448) (lf 7305703368091958116372) (lf 14362935448) (lf 14362935448)) (lf 3375385)) (node (node (lf 855771350710796430) (lf 810742501530304542) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298010295745849426076) (lf 13960110160) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1892455) (lf 8707755003485306273824) (lf 1892455) (lf 1892455)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 105563922071704) (lf 9297969753449839362088) (lf 105563922071704) (lf 105563922071704)) (node (lf 17114325151) (lf 7231763262812585050120) (lf 17114325151) (lf 17114325151)) (node (lf 893035) (lf 103365904662576) (lf 893035) (lf 893035))) (node (node (lf 900803497552822404) (lf 13087703092) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11342749833) (lf 1112497968739041288) (lf 11342749833) (lf 11342749833)) (node (lf 14027399367) (lf 7674512144379207122956) (lf 14027399367) (lf 14027399367)) (lf 8121131109)) (node (node (lf 7822230218758660702340) (lf 98966650126366) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482931) (lf 806234503185203220) (lf 1482931) (lf 1482931)) (node (lf 1080978823360118984) (lf 6493992582353198022670) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114833089)) (node (node (lf 33537319477269) (lf 16912449632) (lf 33537319477269) (lf 33537319477269)) (node (lf 8254873627) (lf 936847139790258212) (lf 8254873627) (lf 8254873627)) (node (lf 6510305311) (lf 6493992588950267789338) (lf 6510305311) (lf 6510305311)) (lf 3260709))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 864790096044884020) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115557105825) (lf 6493947543058389352456) (lf 106115557105825) (lf 106115557105825)) (node (lf 132507057823917) (lf 7674737355146901635140) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918820095354028164) (lf 17047249022) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 130304007577741) (lf 806234502648332300) (lf 130304007577741) (lf 130304007577741)) (node (lf 745551) (lf 6493992581253686394892) (lf 745551) (lf 745551)) (lf 1040503)) (node (node (lf 18143619768341) (lf 138549740404776) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857885867424759956) (lf 12013699092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 8707745986390446866446) (lf 64327135043605) (lf 64327135043605)) (lf 3514795)) (node (node (lf 10805813397) (lf 711654509474201628) (lf 10805813397) (lf 10805813397)) (node (lf 35738221977629) (lf 882808893070671932) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789603) (lf 8707745992987516633114) (lf 15369789603) (lf 15369789603)) (lf 3440943))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 131952938975328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 7231862342004387381256) (lf 1613893) (lf 1613893)) (lf 16175177905)) (node (node (lf 1543675923) (lf 864783491928686632) (lf 1543675923) (lf 1543675923)) (node (lf 11142112670088899641358) (lf 806225706689396750) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1794187) (lf 7674728317161321299980) (lf 1794187) (lf 1794187)) (lf 16980599019)) (node (node (lf 12416393365) (lf 131953073193006) (lf 12416393365) (lf 12416393365)) (node (lf 1466535) (lf 1112503467505221658) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 6493974571253223391252) (lf 14430134471) (lf 14430134471)) (lf 3293453)) (node (node (lf 88521357615255) (lf 810733701276532764) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138605) (lf 1112503470458011718) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307497681061) (lf 7674638256163890004000) (lf 130307497681061) (lf 130307497681061)) (lf 3309885))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (node (lf 31338833158153) (lf 806221308240166920) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821732469624815622) (lf 8707745983091911983112) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2023669)) (node (node (lf 46732801187861) (lf 92369446043676) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369155863667154984) (lf 846775145766289422) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 647239) (lf 6051225688587089690638) (lf 647239) (lf 647239)) (lf 2072827)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 1112503467907874848) (lf 3825541145) (lf 3825541145)) (node (lf 745499) (lf 7231970434992514236436) (lf 745499) (lf 745499)) (lf 3490073)) (node (node (lf 53328528793625) (lf 6862999530218191224862) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 15839158380) (lf 4362592303) (lf 4362592303)) (node (lf 1108012517094375590) (lf 129753110380576) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820312) (lf 864785697729937448) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228243487) (lf 7231754255613330292744) (lf 4228243487) (lf 4228243487)) (node (lf 16175112361) (lf 96768029491236) (lf 16175112361) (lf 16175112361))) (node (node (lf 40134926082057) (lf 3539327) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218129416) (lf 806229004821676040) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8486466154191170060422) (lf 114358336749576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056439)) (node (node (lf 83418980840616371454885892) (lf 105563585773596) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132504104607917) (lf 936826793187762190) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893165199) (lf 7674539167076483022862) (lf 13893165199) (lf 13893165199)) (lf 2072821)) (node (node (lf 8043618172539944263818) (lf 12885884992) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 12013797408) (lf 12416622745) (lf 12416622745)) (node (lf 1794203) (lf 8707745989688981749780) (lf 1794203) (lf 1794203)) (lf 3293467))) (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 811043) (lf 864783495485456424) (lf 811043) (lf 811043)) (node (lf 11806208975238779568160) (lf 5682263782215928414216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129722712165) (lf 7674737344151785357360) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1155211) (lf 14228676692) (lf 1155211) (lf 1155211)) (node (lf 6789194545579406164104) (lf 1062924286836965384) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 7231817308207136849932) (lf 13490512009) (lf 13490512009)) (lf 8389566517)) (node (node (lf 2080579607) (lf 125354929586206) (lf 2080579607) (lf 2080579607)) (node (lf 33538661720085) (lf 882803943187972116) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 90169483231246) (lf 6107603027) (lf 6107603027)) (lf 17047716032)) (node (node (lf 88521223397517) (lf 774706007527112728) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004373065261234) (lf 16577232932) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8523571231) (lf 6936768489915630878746) (lf 8523571231) (lf 8523571231)) (lf 3424553))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 98967590207540) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953526433) (lf 8707556831907562078216) (lf 12953526433) (lf 12953526433)) (node (lf 9298240007368015970476) (lf 8707800060372300988486) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1216014782356905990) (lf 878294296783290396) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 846773498580074636) (lf 882803942651101196) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695949) (lf 8707601870102859120652) (lf 1695949) (lf 1695949)) (lf 2023639)) (node (node (lf 31338296188937) (lf 13423181896) (lf 31338296188937) (lf 31338296188937)) (node (lf 516147) (lf 806234503587856410) (lf 516147) (lf 516147)) (node (lf 14295916693) (lf 8707800029585975410702) (lf 14295916693) (lf 14295916693)) (lf 3490055)) (node (node (lf 10537312397) (lf 7084306414808068325404) (lf 10537312397) (lf 10537312397)) (node (lf 11658900736126696767540) (lf 12617932860) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 59930162520133) (lf 8707800036183045177370) (lf 59930162520133) (lf 59930162520133)) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3408249) (lf 1543626759) (lf 1543626759)) (node (lf 6912598055) (lf 837768493180338228) (lf 6912598055) (lf 6912598055)) (node (lf 11953940565910645915652) (lf 7231916385199915925512) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1974449)) (node (node (lf 14161191059) (lf 107214464286772) (lf 14161191059) (lf 14161191059)) (node (lf 96768768655502) (lf 1112473779885522958) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027432077) (lf 114358605185036) (lf 14027432077) (lf 14027432077)) (lf 17114816699)) (node (node (lf 1269787) (lf 109963242962996) (lf 1269787) (lf 1269787)) (node (lf 1368215) (lf 738678303241830432) (lf 1368215) (lf 1368215)) (node (lf 14430150809) (lf 8707583860102396117012) (lf 14430150809) (lf 14430150809)) (lf 3260687)) (node (node (lf 87421577519247) (lf 9371909845535072895004) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905971885) (lf 13288128563) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443547845) (lf 8707709967489032486944) (lf 16443547845) (lf 16443547845)) (lf 3522881)))) (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 88521357631641) (lf 6862972514117985091624) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575583) (lf 76974940848136) (lf 12953575583) (lf 12953575583)) (node (lf 131956832239784) (lf 107763145932836) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 9740205152083657170950) (lf 13087506460) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879653543) (lf 738665109102297096) (lf 11879653543) (lf 11879653543)) (node (lf 40136939708425) (lf 7231763265011608305676) (lf 40136939708425) (lf 40136939708425)) (lf 2056371)) (node (node (lf 117108525703317) (lf 131951865233436) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080969475564880040) (lf 9529876494) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 62128917192777) (lf 6493974567954688507918) (lf 62128917192777) (lf 62128917192777)) (lf 2072765)) (node (node (lf 18143888236565) (lf 131954818023496) (lf 18143888236565) (lf 18143888236565)) (node (lf 864792845361676440) (lf 846766893926080548) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 138553096569036) (lf 108861583835156) (lf 138553096569036) (lf 138553096569036)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 1134999473396383784) (lf 1351717) (lf 1351717)) (node (lf 106115691421857) (lf 6936642379230459625480) (lf 106115691421857) (lf 106115691421857)) (node (lf 1639378441600868458) (lf 114361021104176) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 147336437276676) (lf 15302418532) (lf 147336437276676) (lf 147336437276676)) (node (lf 163834346553378) (lf 16577003528) (lf 163834346553378) (lf 163834346553378)) (node (lf 1646789) (lf 6051252709085342334988) (lf 1646789) (lf 1646789)) (lf 16980549845)) (node (node (lf 14429659287) (lf 11544100904) (lf 14429659287) (lf 14429659287)) (node (lf 93091568007182266614972436) (lf 936830094340128788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698586323) (lf 8707655914397899292686) (lf 14698586323) (lf 14698586323)) (lf 3162371)) (node (node (lf 103914386186389) (lf 810742501127651352) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 1112497971423395888) (lf 1548349) (lf 1548349)) (node (lf 12913288357932333383710) (lf 8707655920994969059354) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 125906229469349) (lf 105564659777600) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 6936696422425988169736) (lf 581699) (lf 581699)) (lf 62129722499121)) (node (node (lf 96217938911367) (lf 954848892238331932) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763625100) (lf 1112503466565697548) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679499) (lf 7674638245168773726220) (lf 1679499) (lf 1679499)) (lf 2056315)) (node (node (lf 10268893333) (lf 1409144) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123072213014) (lf 1112485875318915098) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16443416773) (lf 6493947549655459119124) (lf 16443416773) (lf 16443416773)) (lf 3260681)) (node (node (lf 1302559) (lf 864785696924631068) (lf 1302559) (lf 1302559)) (node (lf 106115557187757) (lf 1112503470323793988) (lf 106115557187757) (lf 106115557187757)) (node (lf 59930162274341) (lf 7231862355198526914592) (lf 59930162274341) (lf 59930162274341)) (lf 3522871))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 11745419399) (lf 864793389479493690) (lf 11745419399) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 96766150443016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 958515)) (node (node (lf 1220629) (lf 86871619387416) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 738668407637180430) (lf 35737416622121) (lf 35737416622121)) (node (lf 1941709) (lf 6493920524759159963662) (lf 1941709) (lf 1941709)) (lf 2072701)) (node (node (lf 50031738707987) (lf 105565599039546) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362543157) (lf 806241101060374560) (lf 4362543157) (lf 4362543157)) (node (lf 117661972889752) (lf 8707601874500905631764) (lf 117661972889752) (lf 117661972889752)) (lf 3195157)) (node (node (lf 855771900802187414) (lf 7084306415907579953182) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808194401697964) (lf 1062963873282097232) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497435301) (lf 8707745996286051516448) (lf 130307497435301) (lf 130307497435301)) (lf 3227973)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293521) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521290514584) (lf 7084360464600666636328) (lf 88521290514584) (lf 88521290514584)) (node (lf 17114325179) (lf 6051171642093026263048) (lf 17114325179) (lf 17114325179)) (node (lf 131956697792680) (lf 8707800041680603316260) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 110512261111943) (lf 1597612) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879653541) (lf 846775145363636232) (lf 11879653541) (lf 11879653541)) (node (lf 1477224663142154248) (lf 6051198665889813790732) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 9224480056518695862450)) (node (node (lf 6641530511650192507012) (lf 92369580261406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 483379) (lf 1112473780288176148) (lf 483379) (lf 483379)) (node (lf 1513271053890756680) (lf 7674566188674247294990) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1720444884832141374)) (node (node (lf 33537051025429) (lf 15435874400) (lf 33537051025429) (lf 33537051025429)) (node (lf 8254890043) (lf 891811143516471332) (lf 8254890043) (lf 8254890043)) (node (lf 1135026967093543068) (lf 7674566195271317061658) (lf 1135026967093543068) (lf 1135026967093543068)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3391845) (lf 1409359877) (lf 1409359877)) (node (lf 10773132748219717271556) (lf 9372080988917983051816) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575585) (lf 8707529810309797806088) (lf 12953575585) (lf 12953575585)) (node (lf 139104127639781) (lf 108864268189756) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 95118293049477) (lf 16107724912) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 806229005090111500) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399305) (lf 7674566187574735667212) (lf 14027399305) (lf 14027399305)) (lf 16443416757)) (node (node (lf 14429708439) (lf 105564391079976) (lf 14429708439) (lf 14429708439)) (node (lf 134702859460773) (lf 1062930883906732052) (lf 134702859460773) (lf 134702859460773)) (node (lf 8043744303020015894674) (lf 103363622961166) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293443)) (node (node (lf 12684861595) (lf 1135001674298916888) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504349) (lf 11811577904) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181475939) (lf 103364428267546) (lf 7181475939) (lf 7181475939)) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 109962706485320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 8707583853505326350344) (lf 1630403) (lf 1630403)) (lf 1657386792527724592)) (node (node (lf 927837191354310794) (lf 107212853674012) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3288719375) (lf 9396215820) (lf 3288719375) (lf 3288719375)) (node (lf 1794243) (lf 8707709956493916209164) (lf 1794243) (lf 1794243)) (lf 8523833403)) (node (node (lf 101715631349909) (lf 105564793733166) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515671) (lf 891811142845382682) (lf 1515671) (lf 1515671)) (node (lf 1761367) (lf 8707556838504631844884) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 2080595983) (lf 94568469954588) (lf 2080595983) (lf 2080595983)) (node (lf 103916399599773) (lf 13154803780) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789637) (lf 90170691190816) (lf 15369789637) (lf 15369789637)) (lf 3178813))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 1384489) (lf 135799215906830) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848834) (lf 103363220307976) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 811059)) (node (node (lf 29139004497941) (lf 105563317338136) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369129474381430824) (lf 806241099852414990) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5436465223) (lf 7674512145478718750734) (lf 5436465223) (lf 5436465223)) (lf 1711436586065756220)) (node (node (lf 10404369013426366930962) (lf 12483231802) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362543145) (lf 891811143248035872) (lf 4362543145) (lf 4362543145)) (node (lf 14228717720) (lf 7674638249566820237332) (lf 14228717720) (lf 14228717720)) (lf 3408153)) (node (node (lf 1318945) (lf 837764099294576670) (lf 1318945) (lf 1318945)) (node (lf 9298023808193998979228) (lf 13959618640) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1612353544697692198) (lf 108862389141536) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 7084387486198430908456) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 7305550239107557474312) (lf 1581121) (lf 1581121)) (node (lf 1007723) (lf 7305793455477668479024) (lf 1007723) (lf 1007723))) (node (node (lf 900812293645844612) (lf 13087752250) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716705222793) (lf 936847137911209992) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027399367) (lf 8707529812508821061644) (lf 14027399367) (lf 14027399367)) (lf 8121131093)) (node (node (lf 7822230220957683957892) (lf 102265185058846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1532083) (lf 792714901700608020) (lf 1532083) (lf 1532083)) (node (lf 131955422773452) (lf 7231862345302922264590) (lf 131955422773452) (lf 131955422773452)) (lf 17114734785)) (node (node (lf 33537319477261) (lf 16107110512) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550665754) (lf 1112503468176310308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523620439) (lf 7231862351899992031258) (lf 8523620439) (lf 8523620439)) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3408231) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927599102173188) (lf 900818893063913524) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953559217) (lf 6936669400828223897608) (lf 12953559217) (lf 12953559217)) (node (lf 139104127590573) (lf 8707755023276515573828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 783709907374686232) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460010125) (lf 1112479277309526028) (lf 103915460010125) (lf 103915460010125)) (node (lf 876623) (lf 6936714439023520940044) (lf 876623) (lf 876623)) (lf 974951)) (node (node (lf 13745439023113) (lf 11678351406) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 16577101844) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531287650685304900) (lf 107761669537806) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3547567)) (node (node (lf 103914654638221) (lf 711654511084814364) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 1112496872717058108) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772475619) (lf 107762474844186) (lf 15772475619) (lf 15772475619)) (lf 3178801))) (node (node (node (lf 1006706695) (lf 3424627) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113757855876) (lf 11543707744) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 7305649318299359805448) (lf 55531042054213) (lf 55531042054213)) (lf 16175177937)) (node (node (lf 1812111379) (lf 92367030345768) (lf 1812111379) (lf 1812111379)) (node (lf 97318524477583) (lf 1112470481350590478) (lf 97318524477583) (lf 97318524477583)) (node (lf 8634058124478226382986) (lf 107761535320076) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16980599003)) (node (node (lf 10805780617) (lf 11677925422) (lf 10805780617) (lf 10805780617)) (node (lf 1466519) (lf 1062947928685772826) (lf 1466519) (lf 1466519)) (node (lf 14430134423) (lf 6936696429023057936404) (lf 14430134423) (lf 14430134423)) (lf 3326221)) (node (node (lf 88521357615247) (lf 8855247889082935050268) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138589) (lf 1062958370958917683) (lf 106115557138589) (lf 106115557138589)) (node (lf 125909316706469) (lf 8707655924293503942688) (lf 125909316706469) (lf 125909316706469)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061833) (lf 639585917299965960) (lf 31339370061833) (lf 31339370061833)) (node (lf 127008023060679) (lf 107761266884616) (lf 127008023060679) (lf 127008023060679)) (lf 2056437)) (node (node (lf 83417800140907063963435012) (lf 11544002588) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524526761) (lf 882803942785318926) (lf 97318524526761) (lf 97318524526761)) (node (lf 5302181903) (lf 6493947546356924235790) (lf 5302181903) (lf 5302181903)) (lf 16980598973)) (node (node (lf 102815008776339) (lf 12885688384) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639529) (lf 1062937480237834272) (lf 8120639529) (lf 8120639529)) (node (lf 6107586587) (lf 7305757411287486660628) (lf 6107586587) (lf 6107586587)) (lf 3162395)) (node (node (lf 53330676293663) (lf 86869472444446) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 16577822828) (lf 4362592287) (lf 4362592287)) (node (lf 16175128805) (lf 7231916400593078714404) (lf 16175128805) (lf 16175128805)) (lf 3490121))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 286725) (lf 286725)) (node (lf 10625756967207516225564) (lf 900814494748966952) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341871) (lf 7305541231908302716936) (lf 8523341871) (lf 8523341871)) (node (lf 15369576617) (lf 103365099356196) (lf 15369576617) (lf 15369576617))) (node (node (lf 9740061028098481635332) (lf 13087473688) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 1112473779482869768) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489704943750) (lf 129751499767816) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023651)) (node (node (lf 83418980840616371656237060) (lf 109961632350236) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8855301943827497320616) (lf 936847138313863182) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 114363102445710) (lf 8707556835206096961550) (lf 114363102445710) (lf 114363102445710)) (lf 16980549821)) (node (node (lf 8043618171440365453450) (lf 138551351017536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526441) (lf 10738393120) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 107762072190996) (lf 14698569883) (lf 14698569883)) (lf 3326235))) (node (node (node (lf 1204363) (lf 3162463) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 9298023796645367906344) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238511067168) (lf 5903624711100845686792) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 68727060930667) (lf 8707755012281399296048) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171595) (lf 14362894422) (lf 1171595) (lf 1171595)) (node (lf 163831125229602) (lf 1112518859460280328) (lf 163831125229602) (lf 163831125229602)) (node (lf 14027399365) (lf 7305604284502109274124) (lf 14027399365) (lf 14027399365)) (lf 7852564565)) (node (node (lf 1677910023) (lf 131951999451166) (lf 1677910023) (lf 1677910023)) (node (lf 64325524299797) (lf 891811142442729492) (lf 64325524299797) (lf 64325524299797)) (node (lf 5704933395) (lf 7231916388498450808846) (lf 5704933395) (lf 5704933395)) (lf 139654890127552)) (node (node (lf 103914654638235) (lf 774711505085333528) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224227824150620029082) (lf 846773490995847216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523538463) (lf 7231916395095520575514) (lf 8523538463) (lf 8523538463)) (lf 3457321))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 864793394579767354) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953460897) (lf 84671522357256) (lf 12953460897) (lf 12953460897)) (node (lf 9298226494919463764140) (lf 114362497499206) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1216014783430647814) (lf 783712106397941788) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1062952877965025444) (lf 891811141905858572) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679555) (lf 90169349013516) (lf 1679555) (lf 1679555)) (lf 206716307161204)) (node (node (lf 10330428900450345598996) (lf 1409120) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 417831) (lf 1112479278249050138) (lf 417831) (lf 417831)) (node (lf 1745093) (lf 114358739402766) (lf 1745093) (lf 1745093)) (lf 3178761)) (node (node (lf 12684861589) (lf 9297915703657241051164) (lf 12684861589) (lf 12684861589)) (node (lf 11658900734477227950108) (lf 891820490371940420) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 55531981545509) (lf 114359544709146) (lf 55531981545509) (lf 55531981545509)) (lf 3424565))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 11745435815) (lf 864790090944610356) (lf 11745435815) (lf 11745435815)) (node (lf 8412670172896167502018) (lf 7305703361494888349704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16174948529)) (node (node (lf 10403111059) (lf 131948912312387) (lf 10403111059) (lf 10403111059)) (node (lf 104465417232526) (lf 720654009127665678) (lf 104465417232526) (lf 104465417232526)) (node (lf 1679557) (lf 129751768203276) (lf 1679557) (lf 1679557)) (lf 16846250171)) (node (node (lf 50029859676187) (lf 12080382004) (lf 50029859676187) (lf 50029859676187)) (node (lf 2023591) (lf 806234503990509600) (lf 2023591) (lf 2023591)) (node (lf 14430052505) (lf 87970862596116) (lf 14430052505) (lf 14430052505)) (lf 3293455)) (node (node (lf 105014032031887) (lf 85769960816668) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 13289021510) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369543845) (lf 103364830920736) (lf 15369543845) (lf 15369543845)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 7084333443002902364200) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114341567) (lf 5460875831733246869512) (lf 17114341567) (lf 17114341567)) (node (lf 1080990369708572840) (lf 7674737337554715590692) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 9740205152083657170948) (lf 10604339230) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11342766217) (lf 806234502379896840) (lf 11342766217) (lf 11342766217)) (node (lf 44535120453641) (lf 7305550241306580729868) (lf 44535120453641) (lf 44535120453641)) (lf 1859795)) (node (node (lf 99516071190661) (lf 10469965852) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080969475564863656) (lf 12013649934) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1513262256791076936) (lf 6936696425724523053070) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549821)) (node (node (lf 18143888236557) (lf 13422755912) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 846775147242684452) (lf 1531963) (lf 1531963)) (node (lf 119860996178076) (lf 8707800032884510294036) (lf 119860996178076) (lf 119860996178076)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29139809902627) (lf 1080956277599633448) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575613) (lf 7231790284410349322248) (lf 12953575613) (lf 12953575613)) (node (lf 1639378441399517284) (lf 129754184122416) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 17985282052) (lf 15436636262) (lf 17985282052) (lf 17985282052)) (node (lf 1342130966965370914) (lf 806222408020246540) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13490495625) (lf 6493974566855176880140) (lf 13490495625) (lf 13490495625)) (lf 16980549813)) (node (node (lf 10671546515) (lf 95668786282536) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447589) (lf 1112503467102568468) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 96766553096206) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 10537361557) (lf 837764098891923480) (lf 10537361557) (lf 10537361557)) (node (lf 35738222026805) (lf 936845484885434416) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510223393) (lf 96767358402586) (lf 6510223393) (lf 6510223393)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 109962706288712) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 7231844327605877866504) (lf 680003) (lf 680003)) (lf 202317723697232)) (node (node (lf 783713206178758790) (lf 954870333855924252) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707709976289488437388) (lf 1112518859728715788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695939) (lf 8707655913298387664908) (lf 1695939) (lf 1695939)) (lf 8523849851)) (node (node (lf 10805780631) (lf 16912842876) (lf 10805780631) (lf 10805780631)) (node (lf 1515699) (lf 846775146571595802) (lf 1515699) (lf 1515699)) (node (lf 14295802005) (lf 6936669407425293664276) (lf 14295802005) (lf 14295802005)) (lf 3293449)) (node (node (lf 18144022454287) (lf 963864888726962204) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472891) (lf 1062957276212330564) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328208785445) (lf 7305649331493499338784) (lf 64328208785445) (lf 64328208785445)) (lf 3359035))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 15503581351) (lf 1135009369001033786) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 7231970428395444469768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1007715)) (node (node (lf 46730922074131) (lf 92369177608216) (lf 46730922074131) (lf 46730922074131)) (node (lf 62125695688745) (lf 806234502782550030) (lf 62125695688745) (lf 62125695688745)) (node (lf 1679501) (lf 6936642382528994508814) (lf 1679501) (lf 1679501)) (lf 68727732019261)) (node (node (lf 10404224882845128286226) (lf 109963645616186) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825639465) (lf 792721503333777440) (lf 3825639465) (lf 3825639465)) (node (lf 14363033752) (lf 90169885884436) (lf 14363033752) (lf 14363033752)) (lf 3227925)) (node (node (lf 855771900802187406) (lf 9297915704756752678942) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 9298023808194401697948) (lf 1112518864292118608) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134705543946405) (lf 107762877497376) (lf 134705543946405) (lf 134705543946405)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 864779649745649816) (lf 7379508369780556333096) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 6493893499862860808200) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 114360215797796) (lf 1925227) (lf 1925227))) (node (node (lf 92919001325701) (lf 13087653934) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 882803942382665736) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 6493920523659648335884) (lf 13490512069) (lf 13490512069)) (lf 2007157)) (node (node (lf 7822122132367603810436) (lf 11544018974) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 417827) (lf 1112477078823108628) (lf 417827) (lf 417827)) (node (lf 1080978823360118984) (lf 8707583856803861233678) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 140204511772862)) (node (node (lf 33537051025421) (lf 16107044960) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341787) (lf 1112497970618089508) (lf 4228341787) (lf 4228341787)) (node (lf 138552693850268) (lf 8707583863400931000346) (lf 138552693850268) (lf 138552693850268)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927599102173218) (lf 810743601981456430) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115557171361) (lf 81372987424776) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307900350637) (lf 114361826410556) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 112711552966797) (lf 1597560) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511117) (lf 1112473779751305228) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399305) (lf 8707583855704349605900) (lf 14027399305) (lf 14027399305)) (lf 2023543)) (node (node (lf 14429642887) (lf 109962437656616) (lf 14429642887) (lf 14429642887)) (node (lf 6936804533563976614036) (lf 1112518860265586708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 7305793436785970806798) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 88521223348365) (lf 774706007795548188) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860085) (lf 12013928496) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504023779) (lf 7305793443383040573466) (lf 15504023779) (lf 15504023779)) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3506545) (lf 13221666949) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 1144024268058640456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1728707) (lf 87970057289736) (lf 1728707) (lf 1728707)) (lf 1974509)) (node (node (lf 7600842271574514024582) (lf 86867861594142) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637904994319) (lf 16577036300) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925315) (lf 103363488743436) (lf 1925315) (lf 1925315)) (lf 8255266875)) (node (node (lf 10805780629) (lf 109962840309806) (lf 10805780629) (lf 10805780629)) (node (lf 2023609) (lf 936833390257528858) (lf 2023609) (lf 2023609)) (node (lf 5839052823) (lf 84672327663636) (lf 5839052823) (lf 5839052823)) (lf 3244301)) (node (node (lf 2080563215) (lf 1135001674567352348) (lf 2080563215) (lf 2080563215)) (node (lf 139100906021037) (lf 16577495108) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789605) (lf 7231916398394055458848) (lf 15369789605) (lf 15369789605)) (lf 3195197))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 108863664611398) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 7305793433487435923464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 679987)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369155862660497448) (lf 1112485874513608718) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 663631) (lf 8707529813608332689422) (lf 663631) (lf 663631)) (lf 1711436585663037500)) (node (node (lf 10404369013426501148690) (lf 138550948364346) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543129) (lf 936836688792412192) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 8707655917696434176020) (lf 1794139) (lf 1794139)) (lf 3424537)) (node (node (lf 35736342749213) (lf 900814494077878302) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564735) (lf 16577593424) (lf 1564735) (lf 1564735)) (node (lf 15504007367) (lf 8707800039481580060704) (lf 15504007367) (lf 15504007367)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 837761897721184296) (lf 2617548835) (lf 2617548835)) (node (lf 35738221944865) (lf 7674485120582419595272) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906726115) (lf 7674728336952530599984) (lf 15906726115) (lf 15906726115))) (node (node (lf 7379454317793297612932) (lf 12885450816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416589993) (lf 1112503466297262088) (lf 12416589993) (lf 12416589993)) (node (lf 114912455614601) (lf 81373255860236) (lf 114912455614601) (lf 114912455614601)) (lf 8121131061)) (node (node (lf 7822230220957885309060) (lf 105563719991326) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466531) (lf 806241100255068180) (lf 1466531) (lf 1466531)) (node (lf 131955422773448) (lf 7305649321597894688782) (lf 131955422773448) (lf 131955422773448)) (lf 16980517057)) (node (node (lf 33537050976269) (lf 138554572243056) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559963) (lf 1062947929356861476) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510272543) (lf 7674584209669826576410) (lf 6510272543) (lf 6510272543)) (lf 3326245))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 95119098552483) (lf 98967590010932) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953559201) (lf 7231817306008113594376) (lf 12953559201) (lf 12953559201)) (node (lf 9298240007368016167116) (lf 108864805060676) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828892453707914) (lf 878297595049787416) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304812884133) (lf 806241099718197260) (lf 130304812884133) (lf 130304812884133)) (node (lf 876611) (lf 7231862344203410636812) (lf 876611) (lf 876611)) (lf 974935)) (node (node (lf 18143619768329) (lf 12081004596) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857884217955877012) (lf 720660606197432346) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531287650685304852) (lf 7674737325460087685134) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3358983)) (node (node (lf 10805813389) (lf 9371657643955939688476) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311901) (lf 891816092325429308) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504007331) (lf 7674737332057157451802) (lf 15504007331) (lf 15504007331)) (lf 3211569))) (node (node (node (lf 1543577607) (lf 3506547) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 131952939040880) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 7674584199774221926408) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16175177905)) (node (node (lf 1812127763) (lf 131952938975299) (lf 1812127763) (lf 1812127763)) (node (lf 105015240155279) (lf 693632411363393550) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432133) (lf 7674737324360576057356) (lf 14027432133) (lf 14027432133)) (lf 16980598971)) (node (node (lf 12416458905) (lf 138550143057966) (lf 12416458905) (lf 12416458905)) (node (lf 1564839) (lf 10335182874) (lf 1564839) (lf 1564839)) (node (lf 14430036119) (lf 7231844334202947633172) (lf 14430036119) (lf 14430036119)) (lf 3162383)) (node (node (lf 105014166282395) (lf 900805695434719260) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472885) (lf 1062958375723958342) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443613413) (lf 96767761055776) (lf 16443613413) (lf 16443613413)) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920724719606218145828) (lf 806222407751811080) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489772093634) (lf 8707754990291166740488) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2007267)) (node (node (lf 83418980732527781374738436) (lf 95667980976156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 891790796242968590) (lf 106114751783085) (lf 106114751783085)) (node (lf 647183) (lf 6936669404126758780942) (lf 647183) (lf 647183)) (lf 16980599021)) (node (node (lf 120409073901723) (lf 125357211287616) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639513) (lf 1062947929088426016) (lf 8120639513) (lf 8120639513)) (node (lf 8255135771) (lf 8707709960891962720276) (lf 8255135771) (lf 8255135771)) (lf 3195163)) (node (node (lf 53330676293657) (lf 783720904437121064) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 5903588682303826657288) (lf 8523358271) (lf 8523358271)) (node (lf 15504023753) (lf 7305703376888051138596) (lf 15504023753) (lf 15504023753)) (lf 3539273))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 548869) (lf 548869)) (node (lf 10625756967207516225560) (lf 94569275064360) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 7674476113383164837896) (lf 12953575611) (lf 12953575611)) (node (lf 16174882985) (lf 7674728330355460833316) (lf 16174882985) (lf 16174882985))) (node (node (lf 9740205143286557491204) (lf 10470121500) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766245) (lf 806232303356608520) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 5903597691702104670220) (lf 1646665) (lf 1646665)) (lf 2056419)) (node (node (lf 99516071190675) (lf 116558702215196) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080961229026328744) (lf 1062947927880466446) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1712209) (lf 84671925010446) (lf 1712209) (lf 1712209)) (lf 2072813)) (node (node (lf 8043618172539877081226) (lf 13422559304) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526425) (lf 792723697793630244) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 7674737328758622568468) (lf 16846119067) (lf 16846119067)) (lf 3440925))) (node (node (node (lf 1335443) (lf 3211615) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 9371810772940340330536) (lf 15235063971) (lf 15235063971)) (node (lf 11806208974138999439392) (lf 6051198663690790535176) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 68727060930661) (lf 108863462883376) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1269899) (lf 1138784) (lf 1269899) (lf 1269899)) (node (lf 163834346455074) (lf 9127223304) (lf 163834346455074) (lf 163834346455074)) (node (lf 14027399365) (lf 7674539165976971395084) (lf 14027399365) (lf 14027399365)) (lf 7852433461)) (node (node (lf 5838675991) (lf 10604183582) (lf 5838675991) (lf 5838675991)) (node (lf 93091568025198314593337380) (lf 1112497969544347668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 7305703364793423233038) (lf 6107619411) (lf 6107619411)) (lf 17047617728)) (node (node (lf 10805813403) (lf 7084306412609045069848) (lf 10805813403) (lf 10805813403)) (node (lf 1126003273486450842) (lf 846775148047990832) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12913288357932333449294) (lf 7305703371390492999706) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3506473))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552453) (lf 900822191598796858) (lf 95119098552453) (lf 95119098552453)) (node (lf 7121298999747529801888) (lf 6051252706886319079432) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9298240007367613317292) (lf 129755660517446) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1216014783430770703) (lf 878297595318222876) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1062946280693858444) (lf 1112497969007476748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794253) (lf 7231916387398939181068) (lf 1794253) (lf 1794253)) (lf 1693419988264583224)) (node (node (lf 10330428896601853558792) (lf 15302230116) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417815) (lf 792718200235491354) (lf 417815) (lf 417815)) (node (lf 2007253) (lf 129751902421006) (lf 2007253) (lf 2007253)) (lf 3211529)) (node (node (lf 12684861581) (lf 810742501396086812) (lf 12684861581) (lf 12684861581)) (node (lf 11658900736126696718364) (lf 1112497972765573188) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 64328745918533) (lf 129752707727386) (lf 64328745918533) (lf 64328745918533)) (lf 3359031))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 15503532199) (lf 900818887963639860) (lf 15503532199) (lf 15503532199)) (node (lf 7822338331541218279556) (lf 7674638242969750470664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1007733)) (node (node (lf 14161240211) (lf 125357412778084) (lf 14161240211) (lf 14161240211)) (node (lf 855780697969049742) (lf 806232303759261710) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906480325) (lf 5682263785514463297550) (lf 15906480325) (lf 15906480325)) (lf 16846119099)) (node (node (lf 50031738724379) (lf 131953475846196) (lf 50031738724379) (lf 50031738724379)) (node (lf 2023575) (lf 738678307805233184) (lf 2023575) (lf 2023575)) (node (lf 14295834777) (lf 7231862348601457147924) (lf 14295834777) (lf 14295834777)) (lf 3326223)) (node (node (lf 7010483411371519295630) (lf 1144000075715575836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905906333) (lf 13288529990) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079493) (lf 7305793446681575456800) (lf 134706081079493) (lf 134706081079493)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 106113677910169) (lf 9297942731852075089960) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 5682236760618164142088) (lf 12819325103) (lf 12819325103)) (node (lf 126459139653800) (lf 8707755005684329529380) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 92919001325703) (lf 13087522846) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716705222821) (lf 806241099449761800) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120437257) (lf 8707502790911056789516) (lf 44535120437257) (lf 44535120437257)) (lf 1859763)) (node (node (lf 117110136316053) (lf 138548935098396) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 16577052686) (lf 1466419) (lf 1466419)) (node (lf 1513271052884099144) (lf 7231844330904412749838) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980484285)) (node (node (lf 33537319477275) (lf 138551887888456) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228358203) (lf 882803944261713956) (lf 4228358203) (lf 4228358203)) (node (lf 138553096568988) (lf 114359142055956) (lf 138553096568988) (lf 138553096568988)) (lf 3277089))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 1134999473396580392) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115691323553) (lf 7305577260705321746440) (lf 106115691323553) (lf 106115691323553)) (node (lf 1639378441600868452) (lf 7305793462074738245692) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 17985404941) (lf 16107266160) (lf 17985404941) (lf 17985404941)) (node (lf 103915728511141) (lf 806225706555179020) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 6936696424625011425292) (lf 13490495625) (lf 13490495625)) (lf 16443547861)) (node (node (lf 14429642899) (lf 98967321215016) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 1062930883168067604) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602707) (lf 7305757407988951777294) (lf 14698602707) (lf 14698602707)) (lf 3227907)) (node (node (lf 103914386186381) (lf 864785696656195608) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 936847140595564592) (lf 35738222026781) (lf 35738222026781)) (node (lf 193520556703776) (lf 7231970438291049119770) (lf 193520556703776) (lf 193520556703776)) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 1026930677746794568) (lf 125906229436549) (lf 125906229436549)) (node (lf 811075) (lf 7305631303900850290696) (lf 811075) (lf 811075)) (lf 202317723697200)) (node (node (lf 927828394254614662) (lf 1035935127148740636) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1433647) (lf 9395658764) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 96766418878476) (lf 1794255) (lf 1794255)) (lf 8389615707)) (node (node (lf 10268893321) (lf 98967723868206) (lf 10268893321) (lf 10268893321)) (node (lf 1564857) (lf 1112492472388780058) (lf 1564857) (lf 1564857)) (node (lf 14295802005) (lf 7231817312605183361044) (lf 14295802005) (lf 14295802005)) (lf 3326217)) (node (node (lf 2214846491) (lf 94568469757980) (lf 2214846491) (lf 2214846491)) (node (lf 103916399665325) (lf 1112518863486812228) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134604257418382426148) (lf 7674584212968361459744) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440955))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 15503515783) (lf 1135012667535917120) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 7305757404690416893960) (lf 1630279) (lf 1630279)) (lf 1007699)) (node (node (lf 46731190509587) (lf 11543969816) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446959) (lf 1112479277443743758) (lf 62126769446959) (lf 62126769446959)) (node (lf 15906480269) (lf 7231790287708884205582) (lf 15906480269) (lf 15906480269)) (lf 1711436586065756268)) (node (node (lf 10404368998033204142098) (lf 12483035194) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639449) (lf 882803943993278496) (lf 3825639449) (lf 3825639449)) (node (lf 117661972889752) (lf 7231916391796985692180) (lf 117661972889752) (lf 117661972889752)) (lf 3277077)) (node (node (lf 855771900802154638) (lf 783720903766032414) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 9298023808194401632412) (lf 13959299123) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9003074083391570215076) (lf 7674737335355692335136) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 105563922088092) (lf 810740299956912168) (lf 105563922088092) (lf 105563922088092)) (node (lf 17114325167) (lf 6936615357632695353352) (lf 17114325167) (lf 17114325167)) (node (lf 7315742819) (lf 129753378816036) (lf 7315742819) (lf 7315742819))) (node (node (lf 756688309476966532) (lf 12080144436) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12416524453) (lf 891811141637423112) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 7231790286609372577804) (lf 13490512069) (lf 13490512069)) (lf 8389599349)) (node (node (lf 7822230220957885309074) (lf 95668115193886) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 417811) (lf 738671706172063764) (lf 417811) (lf 417811)) (node (lf 114912791199944) (lf 87970459942926) (lf 114912791199944) (lf 114912791199944)) (lf 17114833137)) (node (node (lf 18143888187405) (lf 983136) (lf 18143888187405) (lf 18143888187405)) (node (lf 8254906427) (lf 936838887815667748) (lf 8254906427) (lf 8254906427)) (node (lf 6510305367) (lf 87971265249306) (lf 6510305367) (lf 6510305367)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 837768498280611892) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953559225) (lf 6051225685288554807304) (lf 12953559225) (lf 12953559225)) (node (lf 139104127639725) (lf 129754989428796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907278172292) (lf 16913031292) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812916909) (lf 1112477078286237708) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646729) (lf 87970325725196) (lf 1646729) (lf 1646729)) (lf 991351)) (node (node (lf 1253401) (lf 131952670539816) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 9932529684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 7674728318260832927758) (lf 46734814781461) (lf 46734814781461)) (lf 3326211)) (node (node (lf 103914654638229) (lf 7895918118056491204636) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 16577331248) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772459235) (lf 7674728324857902694426) (lf 15772459235) (lf 15772459235)) (lf 3408175))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 1080980470345105492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1859779) (lf 6936714436824497684488) (lf 1859779) (lf 1859779)) (lf 16175177937)) (node (node (lf 1204243) (lf 107213927809064) (lf 1204243) (lf 1204243)) (node (lf 3154436111) (lf 666610813599121422) (lf 3154436111) (lf 3154436111)) (node (lf 1925339) (lf 7305793435686459179020) (lf 1925339) (lf 1925339)) (lf 17114833147)) (node (node (lf 10268876937) (lf 11677728814) (lf 10268876937) (lf 10268876937)) (node (lf 1564851) (lf 936847139119169562) (lf 1564851) (lf 1564851)) (node (lf 12618104419007622332438) (lf 6051252713483388846100) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3260685)) (node (node (lf 86440483642843358226989070) (lf 6862999529118679597084) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 139100906021021) (lf 936857586157355078) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307497681093) (lf 7305703374689027883040) (lf 130307497681093) (lf 130307497681093)) (lf 3277117))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 26940786647049) (lf 114361222750288) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217785703672605851654) (lf 7674728314962298044424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 111830139851395718072385586)) (node (node (lf 46732801155093) (lf 86871887822876) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369155863667154990) (lf 846754799298174990) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5436465167) (lf 81373390077966) (lf 5436465167) (lf 5436465167)) (lf 16980599021)) (node (node (lf 87421711769747) (lf 109964048269376) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120705081) (lf 936847139521822752) (lf 8120705081) (lf 8120705081)) (node (lf 1007707) (lf 96766955749396) (lf 1007707) (lf 1007707)) (lf 3473689)) (node (node (lf 35736342749209) (lf 1080958479173025822) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 15838576691) (lf 4362592315) (lf 4362592315)) (node (lf 15503777959) (lf 114359947362336) (lf 15503777959) (lf 15503777959)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 9297996775047603634216) (lf 303139) (lf 303139)) (node (lf 96716463925156082222497824) (lf 8707502788712033533960) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846266603) (lf 8707746005082144538672) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812294652502150) (lf 13087801408) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879653513) (lf 1062924286098300936) (lf 11879653513) (lf 11879653513)) (node (lf 1646791) (lf 6051225687487578062860) (lf 1646791) (lf 1646791)) (lf 8389566565)) (node (node (lf 1237015) (lf 109961766567966) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 1112485874916261908) (lf 1466515) (lf 1466515)) (node (lf 131955422757064) (lf 7674584203072756809742) (lf 131955422757064) (lf 131955422757064)) (lf 17047716080)) (node (node (lf 10478020867438799962132) (lf 774704908015468568) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 138001394393243) (lf 11006271524) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523620383) (lf 8707601877799440515098) (lf 8523620383) (lf 8523620383)) (lf 3375401))) (node (node (node (lf 2483200005) (lf 3506535) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063587) (lf 1026919682630516788) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115288670369) (lf 7305604282303086018568) (lf 106115288670369) (lf 106115288670369)) (node (lf 9298240007368016167084) (lf 114362363281476) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7527046286980775231620) (lf 711654507528044572) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 1112485874379390988) (lf 130303739076749) (lf 130303739076749)) (node (lf 876635) (lf 7305649320498383061004) (lf 876635) (lf 876635)) (lf 2089207)) (node (node (lf 18143619751945) (lf 12483657786) (lf 18143619751945) (lf 18143619751945)) (node (lf 466995) (lf 1112477079225761818) (lf 466995) (lf 466995)) (node (lf 1745107) (lf 8707754993589701623822) (lf 1745107) (lf 1745107)) (lf 3383707)) (node (node (lf 12684894365) (lf 6641584557038233780252) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810909) (lf 1062952878165819452) (lf 68723570810909) (lf 68723570810909)) (node (lf 8634112179769926238370) (lf 8707755000186771390490) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244337))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 3154452519) (lf 7084387489496965791790) (lf 3154452519) (lf 3154452519)) (node (lf 11953940559313576148996) (lf 8707601867903835865096) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132507057660081)) (node (node (lf 5570256915) (lf 900815592314437678) (lf 5570256915) (lf 5570256915)) (node (lf 855780697969049742) (lf 806229005224329230) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712333) (lf 8707754992490189996044) (lf 1712333) (lf 1712333)) (lf 17114816747)) (node (node (lf 12416393353) (lf 102266661453876) (lf 12416393353) (lf 12416393353)) (node (lf 1564823) (lf 12013748250) (lf 1564823) (lf 1564823)) (node (lf 1108003719927611542) (lf 7305631310497920057364) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211535)) (node (node (lf 88521357582479) (lf 963856088607408156) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557073053) (lf 1062958371697426502) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906676933) (lf 7231970441589584003104) (lf 15906676933) (lf 15906676933)) (lf 3408193))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 10920688686960707141640) (lf 1112467182413004808) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7896134315035445444742) (lf 108860778528776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2007251)) (node (node (lf 83418980840616371656237074) (lf 98966515908636) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 132504104607919) (lf 891811142040076302) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027448519) (lf 7231817309306648477710) (lf 14027448519) (lf 14027448519)) (lf 16980598973)) (node (node (lf 6862900449933387776138) (lf 126456722931776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 1062937480976498720) (lf 12953526453) (lf 12953526453)) (node (lf 1794259) (lf 103364025614356) (lf 1794259) (lf 1794259)) (lf 3244315)) (node (node (lf 10625612834976808796184) (lf 810742502201393192) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4228341807) (lf 6051162634893771505672) (lf 4228341807) (lf 4228341807)) (node (lf 16175128745) (lf 7674638258362913259556) (lf 16175128745) (lf 16175128745)) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p32132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eaa7e1c06b008e025a7e0cf6f0b213eee2058fbb03dd3efe1c38fa102c13e0620e8f80874b0c6c20883a49f7b0c6c1d24fbb86a6111a7dcc32102311dee3bd80fd10de1da27dbc41d05ed3e7627c8f9c9f6b179412b483d90ce20f27d9c5290d25216642c86769f6301340d480e102353ebe01082549f5b063c65347d39cd21f4a7d5c451095e3cda7d4c18f03323542422c84510e220327d3c2cf05ed3e9629a85928ed71d1c046c8710ed5022e046800101153e8e258851c9f3f198426e8f9e9f430d7c2234f9d9f3a3df27cfc4a50a293e7626f84f11de319847784f9b82061db642f876c9f33036c0b9482d90ca20b27cbc86f0fcd208e43388229f2b099417043a386360e8a7c9c13f1e123e460ff8f8f8ef621bc3c54f8d80d603427c5c06b008a026a7c4c1b11f0f160c2c847918fb61e42069c0a501a53e1620e82049f07114402584ad08d13e0616489409eff0cbc1b44f7d89ea39127bdc0db01f53de626f85169ee313d47b84f77826e04527bac2e905c63dce169893a9ee313f469e4f6f8dba0e8a7b6c4570d253dae16982f68fab21c43ea4f69870e111a7b3ce9510853c2625c8f089ecb054404c4f6385922522254c45109523cda426c4df1de11f5e42687d68eb71f6c3ad4f61832a02ba7afc5450b191e3e426878e9ebb02947a68015019d3d4e0518f529eb7114427480510bca11a27acc0a71eaf03847584f55814a3d4e03580ce9ea30b241284f4f833602ba7a6c4ed014a3d2e0de80b89e9300c40564f47837e08627a2c32104ad1e0601880888e0b21343c046fb8df61c143494f3d9e7a02b27a1c54d0229110e219844306d13d0626284cb1e7f0c7c18e802c9e7b398c3154f3b84e60be23e0c8290f813bf601e8efc9e73009400c84ef017d3cde02a84e50a9e119a79ac039032e02aa799c1df03c20da2798c261048d3cbe41488489e5b13a405f43a180ae11aa19bc31b079e0ce419b83a100a60904070802c9e57012c256846a9e530c64084838306713c5e18d8f169e4f087c72f4f25810e1d763ae886f0e893c8e1a9834f03e1202640484c09e431fa44064f1f807a3c760568f1b8a1a3c663ad87db10293c5e20883a09e2b02b43aa80890e93217c3a44f138ebe3c4643888448fbf1f7c1944f0f853209421cdc31307353c361a9834f03cd223678681f3014e02940f4888c90fb21fc43e4f0d814e02940e781d119f53c2e2bc81d302dd3c2606d816e9e0f3bec05647e990e21fa2782c54508cd3c0e3a880aa9e0305bc77fce690ea13bf6055845d1df71d6c3ed87f09df31d9406347e38fc61f9443d4ef782ae02623e2c8670f891f3643f87cc8d931adc3644ef59aba325c0c68d4e9de717443494ed79dae0ca2778c4b10a293bbe0ad80989db30c4434e8ed89ddb056c10a4eeb8a7e1a4a76cc6b706e23b62774c10f0b1939ee13e834b1cf61e7a194c3110651206643b88188ef30c641ee837f0d5a0ce239cc6b70ef21ce443586c69dbf0dec35b8ede9dcf3b7414047a590a61e92772c7e110cb219c4324ee382923b1c435433d86320cf2770c0a710af0c6c42b4edf85021b1c76ec7a510a621a276dc31906fe0ce276cc6c7064e3b5e3e1886283db152408d41e983d20d7c0f64ed58a421ce440f853c9da708043a988710f191cee39d87e28eeb1dd40a44857880e0e8239fc73f10ae19da768c8210ee11f7e3ef87c390ee1f0a3e3c73f0f8e0d2a3d1c8670f4520e643f88389d9f05141a58e7b0ee11dd63ba88670fc1214642988509d9b1a2c1b4477786f20a040a487a510a61dda765c6b106753b260ad809c952f122454b4ec78e721de2762cc5d0912316272cc31b1cb13b0e18d86bf0dc61a4a760c319066d0cee18c833a9d7f055c04e4e598dc6396275ec4b701353aee41c887f0ee13ae641c887f0f3d301630c862a904321fc41042e5980e300c2448c0485c70b8c1ae82e49d6f055475ac1b904313ace3f6876f909a1dba758c58303013abe18d83a30d060da219ac3190669270e4e18a130766286a756c31b0dba0e9a755c31b07413aa60de805101713a9e0da80a3009a02e2752c44108620da2751c0a3057e13bc02780ba908f211c3f5c85f0fd53a86276804d038602e272bc0511cad120622984809d3f028c02884e901753a7615880ba9cb70c7c0968e5a81a302940684e9b80763a660568e9785ea1d4c43887bc8713029406780d10136026409984150712396a730c0a31cc13a5643787aa8e6302b43aa87310fd6117a749c4490b96117a3d9c4490b96010c22f47358e6a1eca748c0430892117c747c2391d1b1fbc3cdc8290f351eb643887ac9d170314732ce650f59397e01d8e5f01593a26021827709163a1e03080889d0b008400d8e83853e026a740c87710b11fce43787f29cff1e5443887469cfb18643144e7b90fe1f1a73cc291013539de3d5886f0ea139d603380c49ce70a6404d4e71818a39be25d82a69cdb1d44735c86f0eb939a6437877a9ccf1df4732c8710ebd398e42488290eb1398627180ba9cbf08dc72ec7550f2f217c3cb451f8a02034228ec51d0986147a350c6a10de5396e360826706d1396620983a89caf13a42344e5587f607ec2124e538d7e394613685f89c9f157c09585729c9b16c42e7428b853a0a2c1b44e4b86d60eb421042478b6217ca11ec23d048e00b2362c6b70d89) (ReplayFast.packedGroup 6 0x16c169908d09fa031284bc4eb0bd2176484b509f8dfa1a4a84ec06100621d443aa87f30e921fac23b8e8108be11742d882610be61a9441d88050b9d426e0ed9024a13313ac2ee85d1212f3f642c8858d0dfa3baa78ac2771e29425620787e4a113422405550939f9602aa848ce89211f3f2c7a4508d8ebe422e7e48f48a1131d543a4808690ff21fc3a84ff980ae3fe2843c4ad01310a261448096a10b13ac841c7070c79392e3ac87510e6a39ac72550118bbe4042840c8770ebe3f24057507f8e563c0a83ec5df208541ee24b8468a0f339b405850778e521c9c36b87148827104c37187149de7177477950758caa41ce3838728a0e339bc7f0506f89a21902836ce77054d41ae3cb875501613fe627385eb1ff11fb63f6876f020541a638284c0a01b403422e50678bc2182a832c7f10eb602aa831c6590bc2190281dc04b0a9a40ea830c7f30e89417e026811aa0bb013c15880b6a0b70a6404b50598b96087c3168f67054d415e00282a6a0ab172c06d84490c32087c26088090ffe1c143ce87eb02de08e407c8462a0a71b9c1d25051825a04c4016504f9cd6030a826c7050ec6030a825c75f018541260ee885d0309411e375862c8193032473282a6a08b1794821c05109da3fe2820c01f013140fe10f82a6a07b125c72b503b895a119a81cc071005940de3d6861905a61f2400882a6a06b186410f8737101140ce30c87c89edf403422f4e8b85a63a2c7b75031898602e2817c48b08b91ed615387b5101140b62748051017140ae2228216a05312dc2b95027904a20ea812c1a1203d408e14f830aa043089401647cb83423e4a2f6c5db0bda1a4a0eac1d50f95054e0298152a03f03840c0501d806202aa80dc4e500aa153c23650198c321cf280bc05b018540560ad82129fe3016c8014fe180b603123f1c7e30de53f06281807701a93e4e07081149edf186416982a89eaf1b8c20983a29e63074c7858f018012030a74ec49f09010a26144829b06d139ee2818077019d393e30c82d31c97031400582a690ff39ac43bc2d31ce921d60e588718af2214a437c05b10cf0b4c062485f806239ea42ec31b1f810e26035838890b7062c7c94731807a1cc242cc6c31c9d214e01c8f00906b13cc7f0483388923fc2389c6bb1e611b1e0518e9c848f1aec12345f38d7617ca22ec44908b91186224846088c71124231445f8892117a35bc6b70d8d155e35e85568d731ae43894473889611ca23cc44b08f111de2258476864f0c44193432b86220caa23ac44b08e920be1fb8e4a903706847ab47e586363dba3e8c7e50fa11ea63f287a89003219c400474190ce1d023edc86710351cde3ed87368f6b1f6c3da479d8fb61e723c2c7db0f091d9e3ed87668f9321c43e4401390e2004a3cac8710f291cb6417872c903f20bc40f47fb905e1fea414c8531069209643b8858900f21dc43a480590ee20ca034c87f00d11f6641487d88e5f217c39747f790be1fda39ec86f0e791cae437872a900721bc412467790ba19da400c85b0ced130640284c08fff200c26047c9900213023a1c80709811cf63ff84c086971f241a540698e7a01a23a0c74100d11cb63a1806880271cb400947378e6e004a399c73300251cbe39780128e571cac0095013834602e426381809ceb13ec73a5011809611a2795c4511e553cb60518f2c874311441d04eb1814e3ac20c1c0a7030505fe053817e830b029c0c24187814e061a242c453090911f6229847c819b029406640d5814a03521d4c31b07510e9e18d83a68e2b1afc38a4181814e0602299c4550a6502f605180bc817f028c05f40b7814602da233c45108cd03a618f80e886730c6419c4e518d8239422fcc6c10bf1120e229848288ff114c23f45bf88ae16fa232c45108c911b6228846c88d71144235446988a211a2114c31d0451033e05280ce8a3f029428f40bb814602ea05cc0a30171157e361855e9e6f114479b4ea181463a8272bc4511cad403e29a858c9e03064406d8f010161054e1b48153065e044a806c7e90e8d402e2fa8692a013160c7af4fd98b023f62803c453092a3cda802c7530ebd3d7e2728f5ea007074c0614f57814a3d5a800c4c3099e16327ffc0a503b63ac410b801f01ca10bc21f80cd1ffb0b6c1b44ffb8ba6178c3494ff988a21514236422d845a03ea3a9c8710ea53fde25b8fde9feb014c12a4ff380ce112c3a3875f0fea021c04480c3018a11d4093840304be39ea7f8c03d0b961cc23a9c75301593fbe3a3875f010e030c09b81cb04253fb6036806f06d13d2e05184ed1e9539ee3c0808706f239ea7f5c6eb1fd315d42c54eb99d7209f27f3c8470c513f9605184ed037a011405c4fe3891200f47f1850e8e9f1f6c3a74ea989ca028c7544fe3901a3f240554fe1891a143a424c829109218ba7efc15b01430a7c04fc09f002a02827eec45109ca151402b84669d0301843c04297869619dc74087c884b70a5c1b4425384b6006c1294fdb83c60da27ecc57f0d253f5e00681729efb13e47be4fd5896e02627d6c2a106d1364e6c9819b1f59364e65981951b253f4e39a87828f970d2c3f287ca8efb21c43be4fd1870a111a7e7c6130c2216d42fc4fcd80920a6412d4f0588a21394257804b1e093f2e3a38fc990e21d4a7e3c5350ae53f16228805708d13d5e0ed8f569f2f12d428e47ab9f2e)) (q (ReplayFast.packedGroup 6 0x4bc016522b8e0a1d5c05852298d660cea4edc3230326276a913c4f7018d4896790850ea447010422e52218a1e01048f2521f8d3a44ea439c7cd10e5487625b8570a43700f4783845ca43313cc2875217806a485602d8088a42701e4240521180a6044a398c4490e61483e32591caa2df0bdc7ce87c122dd48364c890c0a4173fb404e52098abe11ee23d8572a40f192c2884f019e0205ba902c0450131480e3aa87eb08ba14d42c7459580ce11da2c7c58f098e1652900c41505c144ae0c5912aa3ff063405751fd8132026c1329122a3f7011489751f98a02145a8fbc1c7056a02f28face6902d947ce0d38eb0a3e3019c23a51ef887a08628f6cf190a2147ae3ac8765015a000406151e98c320aaa8f3c06108e94796790845ca3c700f405551e1802a007c2c181b1030a3ac405f859108220f543f25031808a40c47c6512f89de44ba323c6990d8918fe31f84c90c8d477e0418ede8db7048c0fc81488db31b6436d84daa3bb122428651db89da06f42c651d98892123c39851d78d3a1ada369c6d30735475603b850301a1474e36686b88e731a6c39c814487fb0ff421151d187f6108a1f2c3e51e510e960bc83a4a39f0ddc35b8ee5084512ee25d880f0a1d47363258834a39713dc287917d0189472632b84e10a2945760e9857922ba030a882c7551f921fac749910508bd1bf67ec86fd0b15471e01d80aca38b45c441a51c3856202fa3d1c7a310f1470620c8714a37f45d426b9082a37b111418551bb8b1a16542ba86eb0e7a210c31546c7809e1b1a8dcc22104c60a9a8dbc21f0447088c11087a0a20b01843a387f5010e022423b8379220946d68138712a367148429e881710721c4a8d8c5530ad9264e4c9901e8f4309f43d085cea35f401406151ad8b32030a75dc1451d761c4a7ffc1a71ffd201632c8804a357135c32051a98b8217c4139860aa34f069c8d2c5830b1941ce2cb873c900b111483947a1900a1e828d1c4d70b19468635b8ee50841467e01990cca33b1d244079196a33714fc2a390b6a33306a480f5195a32a465e2d6850ca32b00c48b65193a2f214328c8c1bd2191463e2c18184a31b05740a68368a3171bac2c8504fa09e1d1283fc21f20fd46263978754a30f15e40b951858e0e164426b863ca307015c2f2846ca303111410c517fa09e202a8bec7671029412e06d904aa2f745cc3cec79d109545e63a78814a2ef0184849c031212545d6383858aa2e7087c11b51718fee203a8b7c8130a1d398e73180aca2db3c64056516b807202b28b4ce6b0f75459627e9164a2cf002c8a047ab80861eac749516583a2031a8b1c01f013945861a9834f03dd457e2a4858ca2bb1d9c404514b8d62452a8adc21f08be1eac153515988be1fbc3f8879b0e9e08dc8abc00b01113f56245803722ad3ef60ab8fd48dbb1b747de4e8d9d1a08da8abce890b963dba8aac04d09d243f28a9c0430b96118a8a8c06709f6030a8a7c55d08fd453625b809ea29709347605011895e404287ec4ab21f945262558f36a28f3d4c20a8f8ca28b0b4c152514385a6450630c82a6a1bb061486e8180a27f0a6412b43898942140c0388481071211fa89ec4ed036202e289dc3710d6d1e8e3d18280a2730d8c1705137a266136a889d1131d6144d610f8012a26344c407e51338b22163435586d90d2544c60048086932710440c249918ebe1df47854471930e264423889928de3201c378512f857202ea896c5d70bce1a4a895c03300b643343a387450efa39ac78451298a8a1254233504b8896019c0e680132095449e02884e90a8a12ac233512584d216f41144fad851a3eb2891c15f029e0da2890c6190c593ff60678ffd01a1447e1c18338a23b009c06b8257064203ea88dc0db2215446638385909ffb10547fe4e79809201ac73c5117835a44560708184a2270794888c4db030a1b941d1510f8e8e3f2480e4243848600b2886c2730c25442e0e791098af205ba116c22d0e55424e0cb90932199441e2fc860a9fb707947ed457b8af615f429e8677903e19da882c2611d721c4a881c4e7207544063a890ff9cd6438a87ec54d08cd3e3e7c78200a1f7016c86a50f9871a086c87bc619055639dc05750f5a1aa0804879c78f0ec53afe0238ebe9f2706b47c950f180920262877c07b06d143b63a890eb9cd6435627e90d49e13073478480c2a1d3036c07e50e781c24396023854902ae0452871c06709f64352870c06709f607340c69079a0f2030a86fc593030a437620887e4a1b704fc47450d7a1ae1d4286cc189015d435e73590d583a2030a869c05b010d434685c80aaa19f00f405650cd827e021a823c5c1208d395e2ef8e569ce30b4c10f8e708e67140c73d80d1090207842fb82e0872b1cd43994297872a0e6414b50cb89de0afc02780bea19313bc15c80bca18f1dbc3ab50c5807a42ca824c58320923ac2861c1d310a540462739010a0b7012482d50c189fa074c06350bf847e00b285ec1130d66045285dc0ad21733bec22f50b78c3e187434950b581b6064478550b390fe02b2858cfd90d26187c26d50af80aa3d0a2f5c4e70bd542b63ae80848c1317d4304500389fa400a855c2270bea16fa854c02704a917ae2f58fc4a11f09dc8478e80a14f1964852c5e10526184a7facff5067104762678f5e822f047400c8116a1473d247e58780a143) (ReplayFast.packedGroup 6 0x10741e0514586260c548a2536b80c2491a9b4c4f3091a4aa28fcc4df23f14d9e275870f03d64d962c181b30b2506960d2839d03ba05fa9b1c2c101754d8626f8516a6bf138432f85189ecb011c7b2535da2460272777c06b1ddd4d6e0f08faca6b3012c2578e82a6af00f43a951fd80d6011405c9031098647f29aad19726a748d488d535189121eca727c80b1cd620343d68e4ea69f060426780cea69b1e5c3d7534b896247229a4d03310194d1e02d8feea68b100c12f812310bd4d0e083802ca32f13d48cb4f7f80f63dfa7b6c4551ed9466689c81eaa227006400e9112a1bf13b40e180e10b06437c8cc511b8316446a874c18b21d13f1601a8277259d129e25385e51f894d062c181a71ebd4cf6028933ca67f177c956533d89ce129c2ef846888cb139c24a85df08c9469631d858aa253139489450538fce1fc43f58e6b0e9e203c062808905da143a73fc4ed234905f60be905281f309dc01b821f267a117407a80f9011639fc119533d8fde1fc43cd874f046603cc0454e8d9d1a117a738c27700b600d473851f1891647c294bc0510a8a4a5a99dc4a51e6d4ce627e80c2a66f013405f4e7181121d1473587470f5a39c299ac2d31cde219a999c6650a3943d60e890f487ab0f5484a49d589de02fa4e5c3ab138e0cd419e837f0d5a272c1d889d4a04303840bf407b88a601ec81053318d66043c88f532f84c6091a996c37b0d6d4cae3f088650d914ca636886f28eeb04cc0f8437582460dd43ba91d0a64f1d640564ee58d3a3b92992c69d23414c8e0418280a6430ea42078304a63f103c16f531d8d2e1ada194c6a306514c6e1bf93198d5a3b0298bc10903914c561488254a2771b441cd4ee59dca44ea7ebce951cd20aa415284bf1fad4c4e379880710c53bee01e80ad1df6454a72ece5d0471473e34b91cea62346240564f438e16164200bc017004a3d0a887c03100b6443c044530787021ac4125833a9db73b6c0b750718ea239ac3ac873520e104960929306a61f0f8c2c9530d832a0e4405883c526171f5c3ab5309843e08ca983c12325ea3b6e25c80c282231acc0888edaa60b1c1c16453038e920212454c70f0c851ffe3f587fe914f22a4453802ca027076c0d190130172007c26180ce9def011c77b53018a9215ca97fc0c722d20bda97ec1b1017d4bee294855ea5f3011427680baa5ef0c8c4b252f581ba048c0b752f380ee00b291bc8671cd648da978c0db1321216e0c981cd083a04fc42d4ff189fa3fc2977c2d321e7219c8b482f490b7216c0ff90f3202d4bb627180b8a5d7013c15d80ba8a2716b428952e98df21a4a967c061091a4b3a973c50300ee39ec23f81cb0aa616a2967d2cf10694b960568fc9101a4afa971c38306694b86001910aa5bf01c404d52dd81b602343be87d501f605b40fb83c0a5b7006405f52d982ae027a827d04f010d3ebe00a8faea5af13fc24e92d580e21202969c13701154b4627b805b0a1e4b3e8bc8088a59b123441a91791d014b2e0228e609d2f3a5c0574f4788723d1a964c4ed036249d20ecc0e503b20602963c38106694b16142822504a14b0e2f485d90d254b0627a8510a57f13d428751ab898e46aa95ec4e10e1e06fc32285910bd217647ec4fc589ba3f12199c25504a6089c1998692a57718641c884c10e861c1439a8173001a47a2749c0431d261fbc39a8f2f0b96087c30c8e9123d218b4190838d0dd60fc295cc4ef058202f217cc41d05f14ade27186c6a56b066c05848458c96186428888450c514ace01b848f08b94ac67c691fda28e47f2957c03d08b94ab6255854524b546e68dc8246a557137c28a463189d6135c31885928a2f13fc24c8516a553018423b52a79fb2162a952c74f01154a8e3758fa4a54313c427a8d8f09be3bc294fc5e10c7d4a7616782aca5371c2431f517589d645d294cc4e324e943be03c90eea52f13a42335295807202ac78c9218a34b06c48d252939e621d42948c553026e15b2947c64924654a3619189c6a51706740cb8de29d9f123c02d84f70ea21d547358749018a030c04492470246100c12f83791d9d4a260ca8f30a50f055408b5193a326021a942c1570ae54a0e42c8568a50301842458086a3af09f476e86b686570cac3e191d6a4ff148429e51d790c6475a93ecf1b01551d7602d84f7202e1d74923527b8332360a93cc18d23c549de03b850308fd3dae3e08f6aa4eb011405c5273892a1192938c48f0a1949be24f8612a4db1394236526b839a05b2934c0530232009c12b5267827e07fa932c5ad23b9498e27d91f0a4c3070c08b525f89ee143292ec19d0155496e2728464a4b313b40de80bca4af071408b525589da071c05f4a39928a142c4a145ed8bda015c23649c9939228e44e383ad139528e64e483af076628e2929c05b209e02220f6c319063e07b2928c0db007248ac0b94a4580ee3a724e4c9c9146e0ee45224b89963a0c8c5c4523b86360c6491d524f8e061ca2926c1bf07dd492e01b8f6f248d48a60879228a49306e42a780550235491e2478037010d491627b80c49e4b016c79280c4a4872bb402d8a8ca4831c2c166505f86320c7c82f523f837e48f6385858ea47706fc21e870b07d948e60c4858ea46f202c2874f319cd239ac27e8f30a46b1c1440852339f92203428752318f2e1dfa917c5d11fb1434601e90d0a45b))) (q (q (ReplayFast.packedGroup 6 0x3c2627d904a86eb062c78441f783ee0dd28f0c4ed23c1492e247924aa18715e48615251832249428c2c4eb23091ce61be8738a3e313ec8f8525d8082497292dc0312569418e1599062a45313bc9b151f780924b122cac4fb0b2947ae27691f6a1fb015487e46d389c602f2200c4010da53f9e7f3845ea31313b4975411187b604428a2c3dd2635440e1c1922887cb1ab41f24b0b82ca2c2a835c4d10c853e9601e87af0e6a1fac3ac846323c606247d2442f807a112418b83150e5610bc3f381891f4a118a826c2b71151408e73381749feb3c8428748a989d622a27f7c72b0e8a02227decff504a539de0568e7705553c86790845e94b7126c52d4fab853e19642f08f9b896e184a503c03d140d3986189831505552fde0d690e697c704a40f74bb389d62eca5e8c583034e16425d9c5830e1e164259bc03d062e0c447cd91e2954f0f14951810294b713fc8e44a5789fe4aaa52ac80d232d292e3879364948f1cd48f44a07815a1d643cd90cc91070a6404f47438e5e1d8229dc155042512760238fbc885f0c5c18a803d2312478a212c04926290f0e0ee842f042d05967308acf07862f4401e8449062e0c540b28bef2622019c02d8be3154e13fc24e8f7887870f0c7828aa6878705945f783c326762cda1e1c05b1cc22b3c18b8313078615d42c18b5d032205cc27e81d320990f0e7308acf006205945f78f5f031215142528fdd24b62e7c2e0906b21990a260708185203e1044023815103b20a220b2ce61159e05947e4916b015a3d2459b803d154e3eac5e841659fde2ecc27b83c3101a05942128bd1091e2a9c29d85110b5a451229dcbb3154e0a7c1a2866b0a16296c76f8a06884b3fbc5d983c3084a116433a833f0cd6198c52e86c910c620642a2853b14ad10960b28487104e3fbc27b83c30622142c3a18553084a15d4956854509ca3d7c2f1858b147a0f942b9442597660f0c19f86710686169c2d486b903a2220c5c0873b088a109452547438a8a15a20b2c3c3067e19c41a1831302ca2f442558a4714a61b24430887d0d72104c52a4165901a05945fb84f71cc22b3c28786491fde2ecc01e88330e624a645cf85c117c60a4c93741659cc22b3c27b8313062a408c30a84d705561cd43ac91eb22d602b405781cb166e001c0c4901f0e8605945ae5023a4d63fbc5d98e61159e0f0c81184eb220549ae7f78659176545167fb8b80a2071d643cd86410b8243348318b9ea19b0c54188803b04713fbe7f787590e6a45127f7cfef17ee408e7308acf22d62cdc7308acf015a3d2401e8aa722062f427cdcf9b0ea93bf62248efc9fdf398456784f706264514745873500024c9a39bc4f708920c5c18a805b091e00dc2878737102939861e18e61166e013405b8e6103862cda730ce61006601045538f0517a139867f78bef09ee0c5c1899023031239840d881bd16ba2e040e6904d02d9398681190cd0f1a016c5538045031239845d98fef17de0f0c92a81b1037a2f045ae8b81083a07342d68204a19b408c0c4831706261df40d881bd16ba49ac5c050238786408c02d8aa7008a02da811cfef17de0f0c7968bd1089213dc7308bb3062e0c54397876110cd3fbe1e184e3017a0f0c9658aa70066016c8664f5985d60f02730c3c31fde2fbc96584e3154e398474f80bd00b600bc0268bd1166e11247ac4fef87863fbc017936f20462cda9b7c03f00822e7c5e892f989d21b1a7f7c3c31fde016c97c4fef87863fbc97cd2f9154d3fbe1e1936f166e3fbc866cf5908923a7c5e84f59862e0c5439587691eb13fbe9b78b3709ee0f0c18b83151e5a2f44224848f0e56004c3a290cd1fde2e02796c0511e594dbe1e1903d809a408e0e180b69eb306247ac81bd17013d6618b83110a3304fc07d43c3862e0c4c18a83110a322ecc1e18aa700b63d6456782b105722e7c5fb803523d21ebc3cb872f0472112422585c117a240f45f14f59862e0c4c18a8031015a1d643a887350e5612f415544a9835a3d621e1c51917660c4c18a936f159e4dcc5e083c3173e0acc5fb91e90e6a1d648118bef015a45ac01e8b3709522f42811c75909ee02bc8f5916b1ec206240e58b371eb22d721e1c51917664dbc567803b264e14645d9937517ee13ac9b78acf00764dcc5e08313062a0c443cd87350fb208e415582a50b82185416783130622196431e86eb0786106c81153758a322ecc9b78acf00760c5418893750eb21e6c11c85c10b962f442728f82a6eb14645d9936f238e2b3a9b9c51917664dbc5678313062a0adc1578bf7173e47a401d93718e6a4c9a9b7c313062a0c448fd82b117ee2e7c8f4936f0f5e1e5c11c803f1d422cda9b7c5c10b962f449b6c4e91f054a66033844b062e0c5498847d7862a0c4401d82328f770c4c188819b26d914668a287350eb24dc40008519015a2b3a28cc7d726e2016c553805905a6451439a87651cea2f8c74a87bb1026011428c8bef25322e7c15f8bf70c96143c17a848704e6026a94cc31105a6451439a87651cea2f8c9b8805900b62a9c02280010f5e1e5c18a823304e6128c04d4519808a13fc24e84e3090214642ff809a8faf4dc402d8aa7000245143d887050e6a1d643eb82d305d2030417184b909ee02b45f78acf26de4a629b8d1450e6a1d9427e8866a6df0c5c1898311031205cc4a88b5d07a6068c5e08b8126db) (ReplayFast.packedGroup 6 0x13ac18b83131cee12fc5e087bb17022f445ae819502e50526244921882031c1c0348101166e13ac0a982b3007a02b43ac87350f360c4c18a82ab0c2a2e7c32c90cd0b8218f2080c03d015a0c543ac87d90e6a01a42758165068a0d0c1898621054a0b643dc87b7100e05243838100829319c4335831306222dd471a819b0dde0f12080c7db007a02b42248315062e1d443958675068e0cfc1a2866b0ce60c4405481010a6a162c2c78583039203ac29e4101807a02b43aa87eb0eb21e6c90d92b308c6122439687a7106e0a0411985ce80d3075c0df870f02a60af41d584eb02ca0c5c1898315007a02b43ac87510e6a39a473b82a5097e0a245f7806902e62d72034c03d08920c5418b80ad0ea21cac0f98347067e0d141899203090e123c244874100d21e1c3b8814902022d049288a8a820300f40569203059e112418a83170ea21cac02c87550eda39a41898311140e116c080819f02ea16440e584cf01a9075e18b8313007a02b43a88e691cee12fc0eb817316ba0a260d98bb283af0c4c0a9803d015a1d6439a831509d61c3c15282cf03ae39dc30a84bf08920c5c3a8872b00b23f244068e690f360af4188818917660ab4144864905da18f411992a3031a2d8a156cb75031a2d52144c3170626164426780d5039605d49608b3c83af1c3c0a982bd056e05945d68b8703ae06fc1a3833f062e0d1418a803d089202b490187590ea2123c244879b0e561cb43eb87a70501075e0a982b70e1e13ac58d415382a6075c0b284e114e60c3c01e8289015a1d543f587070c8a1704503846315d614d42f485d9254d054e0b281d7055a2bdc0a98317062600f414480ad0ea239a4275878915ba06548c34789807a2c0c05687550fd61db43ac87d9014e069c2c18aa715ae1e2453d88932566136c29a9000954f0c5c1898311033a2a9a3c4c1a721cd0ab60a9816503ae29cc1878315062200f4275870f037e0ab458185910b1e135c29a92bd0c8a2bac2e08788855b075c0b281530e1e06fc01e82ad14f6123c90180ac855b075c0b281530e1e13ac0df82ad15ba15e427a831706260c5401e8449015a49443a8920315ae1cac39e848702a2011c02c8615013a22a43018644855b06fc7c3415382ca075c572815315e20ab45d28af6855b00f41564ba589d605940eb8317062600f43878ba515ba063405587511cd24c6a5d2d3650a6a15249888ad6972f02c498583c09717069c0ed8eb1003e033a0ebc1d70a024d2a57ec6eb254d27c638784e1134706cc7c347899d1e118a0ebcafd0b822e5c7838ba503e62bf42e081650cea0d1c19f8317068a0d0c3358315062200f42248a070e62123c2448b8b015a1d443aa872b0eda1fac3a0806908c61e243b888170292075c951819501f614f20ebc1f302c6076c0eb89f113462c5e3588155223d2a2e5458b1700d63d925d2cafd1e0e17040a9803d174a281c5c580ad0eb21f6484d4b8b8bc22e2a783cafd0b823c1c5cbca070bc22e5a783c5c102ca19d41a38317068a19ac1898315007a11245038f07219e1d443aa8e690e561fac231845f091e122403492a3102e14f40c8931b82e612fc73b52a38bc22d02783c5c10e1e13ac01e93650a6a2d1e783846296372da458d8b47039e4a8a58dd3650a6a152458d509b8f7617845b14ba58b82281c2f08b86966f13ac18b8313007a2e9459b8b47032a02ac3ac87510e6a39a40b984bf1cc12cde0b181a70b06426c0ce900f166d4c5629a9174a58316b49604e7786260c5401e8e7696372c6c5b49311832e2cda57ec65515f94b2e26384d70c894a762d684f523d9426e5a3909b16352bf61898315007a13ac32086151ced0ab63dd930b0159054e32c82ad02ca0a240a98b0309c219042e08a070bc22baa144c03d0c2a4dc4730415382ca0ab494e8af7051229ec5398317061e0c5401e8449091e10bc2e0845f21a2281c3f38189033606740ca8aeb0e562b9456b8add00a601842c180e10952029c0ec8afd00f7077403d8152a58b47b405552b58ab21a4a951c317062600f40c6922b02d90ab632c82aca5330cb4129526b8986134432251ab899a00b2831c6b11d813eae29f85929f4b1b0c099836892e71b0430542ad855a0c5c1898315007a1124056893f0ea21cac02c8fa50612034420389729f4b00f405687590e6a0c4c18a82cf054910be383863e855b0ab421785e1052618fc12983dd060910be1568fa509d61c3c454863f09a2135c2e080d500b210ba7d2c1cb0e1e18fc2e08fa508760fbc20987209f4b0c5c189803d031206cc05587590ea21e6c734816d219a2d02156c2cf06260c5427588a90c2a135c384863f0b823e94156497386260c4426184d10c86418c3f29145146d0a2632c816512e64a8c0b2897314e64a7457b8317061e0c5401e8449140e49ac05685c1031206540ce819b0ea246ac56e8ad715ca1cac02c828892e7196494e84eb00fe0ba419f834506260c447d5829f25320c1c186861f05ba0e8c498895f050245143d4897312ea21b498e529d8cb21c3c27586430c7e135c2e08fa5085e016494e8b0aa5473eac575529d8e1e13ac321861509a20c4c18a929d01a14a66321831306220a7c8318307061a0b748a287e512bd49ae01e80ab0eb21f641898311140e0f142e086eb0c7d457619882529d1b010c746507f807641fa825c4fd22b9)) (q (ReplayFast.packedGroup 6 0x3272566d1d501a213c43258ce1103f018440f483182ee302a367c5c30b8e00dc3258449239a13cc967880d10163c443f487c90fe618ac95985230d9e46d4954481f806e20d4967880d1016203c13a87e90fe61d2422e845f2552479c8cf86a5048e49fc40f883e87371a941b3ce4d048e20e4418417791c20e6c0bb8acb17da2ec49ae90a9173505de1cd8acd0d0a0d941b0836702ee011403580a505c208a48188f8d019a13345a0417785c2011403580a520623e3406684c3099a02ec0f58177047a4c3a566c39b11c22b3455f87bb158e13cc3258153101a1fa43d98abb1e221b0473e85c1053212dc307439ba6e20e6a9bcd0a91c294dde035849ca6eb1cd459647ab8f562cb2854c7b321521fba1cdcce326e20e6a89cc35f2271212642487ee9fcf186473e8fe7108600149b9ce9522814dc69ae92fca6df172c746536388160f7c223535d896e4d4e14c8f8aa0b3186482c534b87763b62072c0e500594c9e02185cb1fcd4c6e18c831d04ad4c462b3858aa61f12dc7c5530b89e6391a97ec04509da4af693a80bb038e0b12958c80f232d495e16384b7128548063248f9a87370e6c6724295852a0a141b44ebf8b96010c2ec4b37859e2cb24d4c4b71d7d0e6e66788e113520e6c279864b02a620343f48b36a373095412b833105910e6e1cd8cb6a2df10748b745a184ae170473e439b8c9626a42798153101a3c4473e85c30b8e170430c862b08921f2440a879110161fcc3f487ad0efa0a6403588e1096e3afc30785f108e632745698acf0b42488c2d6839aa0d312dc9ae49a9935233827bfc3c5101505ee096817a902f073c5ca439b8d9e148c41288010e7e20ec3e78817237214f423b800b228247a4168911b07362f860cc8f84935301ac05284531352011479f8388965b186481f49a99352339225dc7b30086172c3f584bb1fcd26a659688e113522cde3d98cc4965b140c2298ad7165a128459b4b2d999e2cb46724bd98662495a5cac18f1f09078e05281ad0952038408d81e303ca3dfa596c64b11c22cb440992be965b192c797845315ae0124250850300d6120430c862b0dd60a642fb809d164f448c54eca991f82102c20c87229533105c204872291c3238459387bb15322a742458bd89533123c2448a988f77140c3dd4b2791c21b0c243806b164e2b2c5f68bb1008a3e2c04c815705322cb45cd804120d21fbc8a985350ad12c9e36186c1090e01ac2418489158e2f845d58f8b093a192c1398299164e2e54020917b8b9645ec73e50a9808641a62e58ba59e5e186473e87350f3645cc176903e9353333c3f5880f0c964b0465b48e188b202945d2835b069a0d64340868f20d22fac5648baf16ee238454d848b17ae114c03b8f3f009e01345cc85ef05462ca40b082770b9604fc4d448e197d61a3c3408319090e1164052806b008a3e2c04c8f3f1e8249d40ab829916522e642f785cb24022382834c487091e1224554868f0d021164052806b20d22b145ee80451f163cfc14c8b930bde172c455506980d602942298f3f008a2b425d2cba5215241a494c52a78c3245cc3cec79d0c594a8e12d8a8aa537390c2458c80a1bf1bac2c74fb19f6206a42768583207a4c3c86f52999c8a122c6415251801a040a908c5492312437a5aecb5d0df21c0c7758e7ea3fb152486f51bf89da4bf288bc5351cfd41a6854848700d6445c0228f8b23fa2cdc04c82730532130c05d8137031201ac24e9069237e37d47098d8d1b86010c06d911b0efe1db407d92018646071c71a51bf9c2a087c2e58043046e37dc6e28d8f0f26461e734911a9e4318647905117a152338a143c1b32479096e143825aa1cf03940c34f219e422eb2854c489091e2e948548c7ea19b18641a350b18362160c2c950a9974a3f0c0228487166e130c05d91fd1f160a640358489093a41a471384891c8e1224325909b9b1637cc6e0906ba6a64b02834c1af05893f0e2448ba519c13e1e30c83c49e433d9c81f477b827e446c0c580db0ef53c1e0e785790b513a3e2bc9069223539de0c792ba94bf10741c88a5e973f140c5cf41ab81c206ac9084bc18b06060a5d9c1c30b1d2eb62e58628974b140c2438b9f80ee2e1e2408b758bee2d525aec4ed03622bda5aace7b240247525a0c1eb02ee00b259ec40b088d05ee208817b03d52cde035804525612c6e57b858d0e1a3f62581caf70e063f6257bc5910b1e151c7ec4af183360812575c583222d2b960cd819d1ac12b5e052806b00923cfa121c24f04852a9e129877906192a2e00c90a894f70c6418e825894e710e41f94a07898e135c32147db80ea3ff23ebc0771cf6077c7fe47bb8d821b0c03b84848f73076c0c1463189d618fc31886448f6f06540ce8c228f130b740f080cc8f0f05447e14771856e4a6a3a0c03d0e5b45b428746758d821212339c4eb216119c6275863d09ae162a335c4eb237d17a6261906a8bb33c848cb451f9862446c62043c589ea0d1e2bc873c868b04dc139808a868704fc8cf800901f50cfe32c929e851f0a3c94c43138af2073c0b842d980d6011c74142ad86320c6c1f841d7863e0c6c0c2419f819e078c7fe41658e0e3e1a034c0691615054e244850e82031f940c24069807a112418a8317015a1d4439580590eb21cd40348313054a0b3c28f406980d20404383803d015a1d4473487590fb2) (q (ReplayFast.packedGroup 6 0x380a7e1cfc301f146ee2ba91da81f303e471651b1858a496207ccf4d009e01346c88e1724b206f407c82c5120a48fc21e85670431462e00a801903b6068c9a751578a6a15b27e1c64b089213d4287880d0fd24acc652c53523b615d48194b8b859e1eaa5a0c16f07aa2d04635816f17160f525a0cfc3194a2e2c3258f4d002a013c30c93271682316a898c07716832d048ea4fc3994a2e2c2798f4d003200bc02784ed037a293c32584490c3246ec9938535186e11741a387e6994b32145c5c045159b12dc77743d59f860f523ffc1a720022e2a1eac3d5199d1ee62bc87ff0f651a660dc811487ab1a640b78ce507aa13d402c80770c96143c4078749248e04dc40687e9256614d440587f3089244c465243d5959a13d4325850f231600dc40687e908be1704959853515aa2b448ab8ca903b6069c2c181d90f7247cc2c7840f07aa4a8a8abc80d0892455a8c5c64b2316143a5d9c7490fe62eca8c5c80d0fd24acc29a918b0892455c654518b83b6069c80080d4994b3c446528c05034e437a652cca522af15e48195131a362479a74ec5031d393dde09b849f0ae53d169a4850e94a711248194a4f83b647ca34cc699181529360d3821291c34cc419c86ad0b1d1e1e38587288db71a2438a469982de056c3c3864b00d623847a282cd093a12dc7bb809f14a229344d8836f05420a34301857114a6293c36186990d6e172c4358ab91d8e3ccc36d89f49e8b3d140b74cd3851a12dc7d285708f0f23840b7815b1e8a0b3466981b90f0e3adc2a483851ef7163c98c811699a7330c6698c9b06463dde25b809f14760a8419a4f4582b606fc8f748e182de15ee035815b20b505de20482e082df23840bb857b02de4a42759c61923161d2a423c18f027e0c8c7bd416f82de38aa3a5c45f108e18b22bec21b1e8912e625c857d236a11da0b7c16f1bed17160c785c482df39249bc8eb3190646240b787470e961e3c01b87e908ba14d43be8e35083a01340e192111b8a073c0c78f77221505be6418eb3231238d402680370a92070c9088dc5083a073c2bc818f226204dc08b81150642035c0b787830fb2437c1e34eb3990639248ab8eb2a22f1fa488b4eb3806e3acc3a3877d0fd2117429a8d8f223639fc6e24eb39d66363a88bd11708b944c60e7808703fe00243c6877d22153ace71a841d006e04fc0cc8f911b8a39fc29a845d1d6644c28abd157231238527bbc1ff01ae3dda2e2c8170f1a1df42e24f91839e3e4488d537b833203f29b8c5fd0909455e01b87b30b9609dc3f88e8d0e9e455a948c57b19c53fae0438089026e09cc9344bd98a922f620f1c05303c51b3e16791408af705dc47086cf09ea15ec7f592911bba465c40687e90f66380a912d2250f654a462bd8ddd232e15ec635880b100608ac9488e2700ee140c2d68bb5176e127c23f84810aa617d47838b5d1b594a4601b880d0fd2117c407874910161fcc03092a926d6022475cc71304c2050c75c4feb8af638b240fc18f0b8b0e44189457b903e15ec2e24fe983263e622bdc4f50af6207c276880d0fd24acc29a8f110c9611246028feb2065207e40f8df89c9b03c4119481fa32e207c726857b1fd2465a930c2771c2d48e61918232a22b09dc13a8e0f06ce13cc954509ba6d6022c13b8e0e9fd320343f492b30a6a203c3a48795006e385c13b821f0466022c1908137027e49846c84a9f953e383a6b5cd6b1d1236227f3c64b05f1393672691969f63089c2df4e4d9c9a207e40f857a9767479c948936a903f192c4068f11180a1bac3f492b30a6a20543c8880f0e921eb4276881f1f622ecc3258f11180a1bac30c87e9256614d422492a11fd21f227d8c13f233e022c0059141059e0bac7d88fc0903f192c4068f11180a1bac30c87e9256614d427684491f3a3f9c3e48575103e164c0d8909aa153154c7834fe79e22186460287c90dd615d47f3481f89e6207a818c6eb18093ec60e5923903fd39368cb857b101a1fa49598535102a1e443be9031231216b47268fb11c6e205c6e35031a23639fc6e3502784e6095a726cd7d102e39fc6a94aa38a6a49a254fc4f300c24aa4044827506cd149e29390268af715ec62a4a5d94823b6452e45c58c964afa2bdce4d0af612ec8cb85c5184e12ec8cb880b101a1fa43d684490c322a8c29a845d000a47a41c68aeb153d2a8e7d88a9f878a30da2e2c041097620343be87e908ba14d488d8e7f186d15ee8cb8c5f008620343f4845d08be17342e2880b1006112481884f50a6a30cc7d88c430af6186c29a8c331f62310c5518a9f0b5a3c1c33bc5210cee49fa2bdcaa3153e15ec3e4503198be010c40687e908ba14d43ea877d2062317c0758c71058a10740cc832307820e444e581b1188540c688d828718853936642919709ea462440687e90f5a393429a922308ba00148f48c73186a0e341c88aeb1889393630c880d08921f242ba864b0c322034788862b0dd639327f3c4ed0386164a726c4ed0b152fb6076872a835306a488a4b9b8b5a081a367cccf0d9e33944708acd89763312418c41d128112ee32584ba8d9f32dc67288e110621b3c5664a458a062912367c2cf0c962b4c56786191fce1b3c67080771683140c5aa826d1d392b3667288e11062475456691cd19c12b3601b880d101e1fa43a4845f0b822b3400a802100b2467c04482732372) (ReplayFast.packedGroup 6 0x78428480f92536079464042a18b621a942e78ed5106d07967219091007a02b427c909c83c307940ad806b0a1203e474c84b716821274777809f003209cc1f081e117e20a821f0cf55099e00f470a8d8f0b960f8405887590eaa1e6c3f5823b08c614d41919001037e38d21f0c189032206046e242a18542056c66941e58a1237dc28480f9007a3a64056875907c2079428184a100d603e42848e990af6055c0af8137090217dc3dd845300920a6456b9069007a02b43aa876d0ea239a42fb87bb1b1e446c6e28fdb0b063f0420784170812061c46485fb0e4d15ee01e80ad0eb201ac82d83e0844f0634915873883cb14246fb80f91d32142401e80ad0eb20f8407c803d0a123a6405687510eaa1fac0f2857b02ae12dc734806b014a012414c82270b82118c29a8d8f032e446c6e285830ad2216422a8531005a43e40c34227826e02b43aa876d0c1e089c6c788c9832e4472113c0a5044e17e472882251191089e22b8227005915ee07c806b0a12416c01e80ad0eb20f861f08ba51c290f862e58e1483cb03e401e80ad0eae1e3c3aa87eb0ea239a428481cb153204dc0ab81e508c614d46c78197223607fc2bd8dc483cb142474c8a990b9638540ab80f90a1207940cb8d8e83cb01ac07c803d015a1d5c3c781cb026e053c0ab87550eda142405281ff0836107471a904703ca0f846c7504783d6106438587229ecb0c6408c4a99896e2a622bdc41d0af523268d580d287c31704024829926360a640248137096e1704307911d0d82448c112825704aa00b419083e11192116c0824e998a123922593c55f0ad11ee62c181868e730634885457b850e38d2284c57b091e142463585090af6121c07c806b0e72140c3dd847f0aba1ee47b2815b1eaa027c0e581e103b6495a3dcc5091bba03e42bd8509090e1ce471690cf1f9220343aa87eb0ea2200c3ac8f2f09ea140c035847f0ab215742a98481015216b49608f070c9236b43dc8d77164e380c8a985350ae60a1c0af8e19059a0cd451ec32314792c9e5da850300d612042fb87bb20b60a6430c91230c26411c54e47398a1215ec2448e268a1315ec24787390c96321439c864b0af61424285848701f201ac59385030f7611fc2ae8e992316056c7aa809f03c2076c84d91c70ea2200c97385791b8d3a6659385030af6121c035847f0aa61ce432585090a16192407c803d1bf202b43a8875510061fac7838dc70a0601ac24085f717f211fc2ac855d0f763a64904815f1fb639ea74cc50300d612042fa8bf908fe15642ae87bb007a14d423185c10c26151c7d686930df22a72593c7390c9615ec2448e46953348742b9813325f51ce607c857b0912123c243803d0e722c9c74c930b015a1d64797850300ee12042fb85f508fe15643dd91d515522a64969918c953315cc2a386930df22a64170530b890e122459392f5891e321274cc0f90af6121c2448739164e123c63f4b27807a056c04f8273164e47541678e98a1372e747d64b2784e6056c035803d015a1d643e082f5059e03340f082a117ca334a39cc0f90af6123c01e80ad1f92203439c92c118a91ce607c803d0e7202b43aa87eb0eb23cbc2bd848700d6426c281847f09024bd474e85f70ab215743dd8dd31706172c8a9862f0a6a48243758b26a5eb426c2298ad70af6121c281806b09021eec07c803d0e7202b43ac8f2f0bee416c89192d3980a1bac54e4bd982ae2f6288ac15f1f49426e07c857b091237cc74ec03d1ad74a740564bb382ae4c0239cc0f9007a02b47e4880d0e711ee60ab854924111ce69608df88af703e42bd8739269e1924635803d23b202b490d85c10eaa14d43a48345093e1ee454f8e26868b15cc1a28612953f00f4056921b0ea21d5429a8bb293a713cc882473981f21ce43259326939706fc2c7473981f215ec9bc930b0e7201dc2818c851c2e498474e849f238e11fc3aa921b0aba15643a4853525a6482239cc03d0e7202b43ac87510eaa1e6c3f987490fd6426c957845f026e14d43528a9f222a1e040058233064203dc6b5899f8372045a39cd327007a02a462f91c70eb21d4490d879b0fb239a429a923f18e20b3439c8195033a310c40d8c328e7314d491f8c7103e6272c61981550372206c4cf89d318861ce42bc92f49397317c10f80eb064608cc17883c10722272c9c4c1a718854e1e90c8f19238d4c2e9bc80f9261601dc28187bb264e19245fc8e9d093e17dc23f855d270b110c39487270dae1c548e084171f814c2e11580f90af64c2a9c1c43d0f0d4e062d68986a6ff0dfc1b4530b807a4c2c7238c85213a02b29bed19718a5495e7d68b4910e22c722bdc0f926fa02a42bd9256a6fb03e49be803d254637729bec0f9007a39cc9bcc0f91bf24d5e27a8732a69f03e4993d2bf26ae2032951ca5501593f0e31183c49ce7192c9724b878aa615a25a0c0491ce529567e48a548e6716b478f416fa2da486207cc16f1f86121c3998b4101f2121c7a680151906122c7228503170d47be29a9152a31701247775013a316404a7e1c7331f86013c8f780f926f238aa948c155242306d408951ef81f239227e1c16f1e9a1cce07c8ce287ab064c95d40f982de0f5407c8489091e121c7a68015008a1ccc63f4b41808a3bba07cc16f07aa03e45a047b989e6389a07cc0f91f863d34027918b0c3213d42248dad0f72))))) (q (q (q (ReplayFast.packedGroup 6 0x170441982e9059e0b6c4e98e351702186473091410552002c110838f010e04f442f86b514ee3f6c0ac909316552e060cd80ad0ea239a43ac8735051e37124e9c2cf015a1d6439a90252282002c66948099066047c70a4739807a1ce239fc6631011169e331860a872f047c23c8df6823f4d5c08f847918a90d0e7529076823f00f40568fc9101a465c08f432f832e04fc1a185a703fd056619781591545047e08f803d015a0ba44e984791be50e4e3318612823f00f40568fc9101a465c1f0883308f2374c3dd8293023e4752147c39123d200340b6411f807a02b43aa87490eb21cd48ec85c30b8e170490d883308f20ba416782db05ba2e045c2861922820aa40058221071a0224923837904fa1e7c08f8de507263c0c39f8d970a6e2bac6b2411f970a2e0c5c082e9055e0a3c81283691aca047c29b885f072e1cfa404c43b06090f864048c8310120f8402d8f490ea239ac68f90d51e9211e417491051bdd347e404926e87c300f468f82930e6202b42e087510fe64e3469e866307c2182a404c809235a11e427b8f1f0b5a31528d6c479101200f49518c10901300f4224939109ee016c8ec8f4921ee3c7c3a8875b0c4639ac8d68808a72300f40568fc9101a11e49c7d1971a2d49be331803d271a016c7a487310eaa17043a4808904e649ba9c6c6631a3e0a4c39885c124dd4e2e094816088f311e431080a9088a198c1858293088a1c9c39486d70612470410b83e705954de60ed8186a69f1fcc8f353458cc60c2a985c575030d11e623c82dd088a4c063319076a5cf0a4c331830c87d71bac1f552df8af2065495d51d786f6475a969c5cb0e954ad63328f969cc7398c31752a796be2d841b4529b855e0c1294cc15d0c26411c358838aa4af17bc307523d833a4a32915c3231b1d1c36358911e8dff1bfc3868fd90d2614fc2ac90010a66007c23f51e58a6a1bac4e5504f80b6413a679cd03032233ca7bdc155037215247bd5105807a4412080c019020146e624f898aa20b13ec88251ab9e923f2c869407b8b06076403d5025855e457203dc1b900a6029c2c1902501c201ea85dc5c1217543de27b872c9cc700f47314be797ce086268fc8331a3d2f9e09482168e230eec49e45a7833a03dc1d68087001643da23ccff717ce11e42d386630e22121c28e8c829bc7106439347118cc61c4428e8de28e2320cc2588c5c8b4f2f9c23c8663088a46ac8dc84f7090e00f405687590ea21d5479788030fd61c9c39487110dd631842e591530c5e18b429a850b097e15a42a985a6a37346ac2438be708f2198c2228621007a116460985cb0e521bac3548273254d46ae5f38479223b20cc6304be79fee2f9c23c8663090e147488e8c829c97392c056511d8cc61114927848709124472890c6d7082e1c5288ec2930cc600f405687550fd61c9c39486130d7e1b5c2e085d508c614d45548c7f256a15a284ec0ad0eb21d4439a8e6b2139442e29a90f9a3ca143a5f3cff717cd42768b380c497cf11e45f38663052600f405687510fe61cc42e086130c16127c2f8859518fd3ad625192de97cf11e47fb8c209617054475a46a9a08e1aa43094479888a3fac01e80ad0eb23cbc23c8487091e2c2c02d8487007a02b43aa87490eb23cbc3318445249e188422c8be70e4e1ca436b904704e6021409b85730b12426e8e08214a08f184c30885b50bdd2f9e243866305261ca430986eb0b824482585c6630e521bac89085c10b96184c1498d1e88f300f405687312436170482387550e9200f402d8087011214d44198feb0cc60ba423c447b8396085223cc273026e016c3a887f30ada182c2a985f108f211ec02d87550e921d447358e4509ee030c7f08b0b17ce4d124e9c03d13a5411e4198d230e62170433182930c260a4c39885c1007a02b43a887f31fd6198c24f860b0be235149b48d409e070e440ca8fd71e053fae3318fa28a371334262851a9dd7151c7754fd580ee11fa7cec6610a393bbe330861283570cc40d54ed58cc20d1275dc06b16813a660c880aa954700f422f92af0b822a8a6f1c83318b92fce6fa85cb1b9d2fbe0d6858e953306540c68de28ee7071491e473989f24412284c4b7168103e628480f91c551b3e0ab905a8973152408b43cd834e2f0214bc155260103e689880f883cb15242c741e1842e101c1e687e481f3142472281e10d9e07cc0f285091faa03e454c8e1482e71484093813b828a1dcc40c853c81f3079407c81e109161cc42e185c7007a02b43aa8749119209d413d8fd50d9e1d442848e1501f2122c90d8535007a018404388c90fe639a428480a90892363c41b853701da04ec07a821b17de2fcc2e082730e7200645278dc5052e12e40b94e818372163a0f0c50903c2320a367c0f903ca078428486cf253220cc70a46cf8a12391407c850903c2079464180a9007a02b43aa87490eb21cd4245806111921cc490d82730b8214d4740805323723fac10d802104820cc419786cf019a24ec1758b3d12813a0624580611bee334e8498d8e97db05540dc858f042a451408b4a9981f200f405687550e921d443f9805301d602a4224848b00c22324398808704e609ec2e091b904363e74395847702423aea34cc1550a921a62464c48b1d0120de5f680868e73095412b82c907c6272a2bdc37f1281127627c834687c317c427c92a883cb) (ReplayFast.packedGroup 6 0x20346d884f1019a448c205830b0c921cb47244db1a32e2faa138c03d032e02c43aa87eb08be1db43a887f304e217c423b800901f608c449a4d31a32e390a319c633090e0a7c04f8ff71cf21164035815f029e34c43dd85031cf647547ea8ffd082a158c9b38db09a8728e44a44d31890e0a7c3198d43056e196435a8d309a87121c14f809f1cf211646a182db05ba3b3489186810d1e39442f786630c193b3636086790d0a495a6a1c63308760a7c9a24633890e0a7c04f8e7908b218cc6a187bb1cf6475416d8415053e448c6d8c6810cc6411a341c6831d9935f68f680ac9a7b0a7c69e4d438c66121c73c8d430cc60a7c0548d3c9a87121c14f82db0cc6273635a8fce936b273c4da859d139918ce243806b053e026c00e809f1fee029432c8d430a0639ec8ea8fd5082a04a42b181eb0c2613ac2c184db0c66162a6a1c659090e0a7c01e806b09d6340c06884cf0e0e45d47cd85350b221704231818920c9340e14f86590d6a340a698c3071a070b6c7e740e38a86038c08a47b78f6e30ec0c88c2a98e306dc38781e482db05b40b8800d097e0aaa54cca991b62066c6ca4bf380b6467a03dc1b900f52e169458d63033635f2386c53f0a6509463868250873b07741ce83cc965f137c2c1915e8c63117c22e85c10a6a18c2595cb8501592a9e01e8a3b815a1d543f5845f0b8226c2502ca05046228ea19fc2b3067d1ce627991dc80c7486c01e80ad0eaa1fac22f85c10a6a018c32c866a810308cc004808101f519962e0838f8cb210ba19fc65905261784553833e80c7199495a80630cca4e3414f811f0e722cbc1c78df5032e2cac8684b858eaa1fac777845e966717049004b2f823e00f46b192a31b191ce67fb866580c6047c5978739166630cc6298f350ea23f24735880d232e3204332849b21c631f2599c063165e1ce408f803d08920ba402d91ab1e92486c3a887551cd61d243f5808908be0de43528b3300b643546b14739823e33d460f8d152126018479a8d3f1f9220348cb87391a852cbe7f58063271a047c01e844905d202b490d87510eaa1d243f5845f0d4a2cbc6408d8d2356016c90a837916652cbe90d853503e6047c1748525165e30cc63e849f170a24140d390c318852e160c4819d0b1e1c2c6384b2f807a02b490d87550fd6117c35287490ea211248d5805b242a0de45978b33a36e20da597cb2f16663b3a5bfc44520ed2dee3f48b0181ea11720f1c4ff03c52a8e2588572953f1114394406380c600f485d8a578cb226c690d85350cd526862798a9e903b073c68147a595fe2c0434947258e0e1c922d9c4d70b25018e0318b852435149601e80ad08f73f2440687510fe639ac76a925e871f00f405687550fd6117c2e0829f14ad0cbe14f8d1e844739ac3f98ed4822f101c185406380c60cbc111811704460a4c08f803d190202b43aa8fc924361fac406845f0b824094638853526fa014c01e81550f963a045518c430dd60c849864223823e0ba401e91ab243611247a4875100b608ac3aa8749242a1fac22f83790d4a088c39585250eb21cd4075853d06f2088c40e88290f4a173c13e85b304be0a9a197c11f007a307c197811f00c60a4c01e8d43015a1d547e487eb101a117c2e090251a624e4401e80ad0eaa1fac90d853500a606e40aa81e515461f2c3758321261a3412090cf49007a04f47674063a71a018c1c781178cca047c01e80ad0ea24aac0c481ad1e62310a031d38d023e018c08b8c8118a613dc399411781d6047c01e8f4900b61d443aa8e6b0fd6117c86a8b7b17e62dfc7674063823e048464082e9023e26c490d8535007a02b43a88e6b0eb21e6c62f81f3037205545f6811703960c8423d9151001601940318c7d04661ddc24f89a09363486c29a803d015a1d4473587590f3643dc3248c5f03e611640c4920302aa2fb408b81cb064211ec8a29151001601940318c7d04661ddc24f8273253226c41f18f7a8243047c01e91ab1e92016c3aa921b0e9248543aa87eb08be1a941bc85350ea204dc0f980eb089206e408b847b1c2608bc3958525024204ea23dc7511cd613dc90180c3228a11ea9c8d1971a294e3608f8d46a6ff062495552e789fa413a955c4b10a9240049554f6f8b823dba96cc4eb02c92e1629a8b84a50b128c23f526f8e0e0cfa8d6c70f09d6191288ec6590876441638487289ecb1cc4777c5c11f353b56931859d22a1398625b92d89a7b0b2c1834b2b8b822caa68fc07113512b965728e3499a70c7c7b24b85896e4a1208fc11f17031cc42e08b808f0f0abc3c34b81853e2cae3318f9a94ef1d6439a873f2281295e90090f693a739d439fc2cf0e7d217e25b8e7890130c6418e82508f0f10ec97346b58d8218421cbc43b0f0d047e39885c1072e0a4c35a811e8e73199424dc49b14ad1ad62588eee872f0e5c88e43e192e60f8228ac4b11f390f860fc8256872f047c1c7c03d065f02b43aa87490962486c29a87310b823b520fcc31926fd078e24d8514827b02b47e4880d0ea239ac27b91ab202e07e492f411f827a047c6414159871a087c8f4413d823e0f841cb8809027a00f405682e90e7239ec722413d852604f40ac8e35039600f405687570f1e1d543b68749243614d41748b81065e2fd45f88d8f0e72078c722415985260abc39f413d839600f405687550fd61d243ac87350e62)) (q (ReplayFast.packedGroup 6 0x2841a6835b06360c7c575858314d205840c38189036206cc0e58811090e2b4459c81890b5a00e405587570f1e0804102813f08362a4c53185890ae520462d684f514de2a3c53c813f04021e3c4089196951f00e493e4a6f95022abc78d901c94db0c7418f8453207126660d88a688fc715243f149838386417a417c06b15751f7e1b583ad0fbe20ba43cc1b314d11f8e023815719a507ee5b581fb0fc616b443c48f18d464ca243cc357069a111c55e8b6b10f20f7c4a24879921206345348b488fc72dac4788879174e0c6c18c85ad12de25944c186d10d461f8c41749838e16266243ccba706360c644b589610e16261436886a30de621e4432921f130523c60fd831b06320eac478896b12c20ed44a09305130923c65b585ad06360c644b783ad12c907ee7508357069a29b42238ba716d62c740cc8a6f111a0c741ad831b06320c7c0d88a8f12be25bc4b5889b171207ec0fe804f123623c401681e700d60582547c357069a29b42238ba716d62c740cc8a6f03620e445a44a6f86360c6448088ff075a240a536cb6b069a0d6c0e38ea109da29a458e927516922a3c0b0818b21b529ae16089d494d3160c0eb4a65838e1c3c16082ac94c70c6c18c8a6514c629b41d68a6894c70c6c18c83b10776298a532c31b0632299453583b514dd47762ee8672a36f123c08f51ad8f1608028d4c05722513f3e1458fcea34b0354752834f20ed3f6e9bd80fb08b60eec31642dda23636da073c55901cd03567ed836905ba03528afc6490685456e29a85c10cd544562ee922ea22700ec6b550e58912047a83fc4cf0b252026149880889e31524278857f25053ff627681b11ffa44f242ec01910b93ff600c858310bb0614758841110b93f7e030883522f2467a7ead12718f13f2e15c893c9ddf121c94b470d89da1b1a073c0e70e1923861c188e09dbf00c40438fcb22d53b3e32e8d3c9d1f0a4c742c6631d093a362f292ac9d0b179425586129cf30acc9374e5d8cc60e5a728c06109122034405880f0fd21fcc3a4845f26d246a40444e138b8234f638384eb0ce2466c31e4d038e924ac2668c5c10ce1268624489a0997712ac3064c9781b641fa192c1cf223615e41924c938cc61ca25fdc5c125592fe6245917691df24f497188ee973713b4052913d0b0606c48894b8b896247e259ac37b04f9217e356833c82bf42dc8d640a190be057c0508bd500d64d620afc0a100d602940af8abb17a5275e191839113ad067e0cf911a957711440258f3e94e3076c06784cf030d20ae2568ef68f0b00ec058415fa6ee057a0cfcf070f0a20aa0afc19f02bd080e01f8199064603ea0afcff700d60a7c25b809f01360064101866300d6057c0a78ffd099e2fec89182db019a0c1c18581eb07be0f2c0c242038406198c14f84b7013e18845fd912305b634f2101cff700d64d6405082031c81299e191823884070a7c32c8bfb00d64d6495a80a1157612dc04f813722460b6c06683070616072c15b841b1f361704533820314e202b43ab878f1735299e55d8cd91c0e36045338e3495772ad464b803f19792ad601d80391acd080e64b8cbd196233442d6821f03320c8c10182390f2a1e32538cd5d1b96377c533c21f04e128a62258e8e84e306741918e5d016102869bb885f014209c40cf8cc48a270a7c75e425d966a2cc41b440a18142067e14f930e8143028495a827119c6067c2438fde833f09c40cf8ce5089201ac3d987e7171603340ed8f871951028695a827115a2338c289848704ba140c73d91d51faa028416d82dd2229144e138819f19ca08ac3d987e70fd639a44078271196e067c5688ad5193a1164035829f096e027c0af814f1ffa130c289911b0c9232a45fd91231f360b6c82386a91a7a1abc9b2419f9fee067a413cab515660da219fc04910110c963be88270b550b6625b8610833f4ddc0cf848705b214049af42d9833e121c8fd827100d613ac16c8f8d019e0b6c16e83250f760a7c7098fd5029e448c2b181eb159219643098583234a350a192c4871a050b660cf91fb04e2140c12e429b8ede1e6212ecce3091233820cfc19f0a0212cc9af419f867e0b648fd827100d62fe46608abb157209740cf829b02be453212ed1fb04e232ac26885ad23f62ae455d8c9300fe0ba414f8659096e2fec826809f19764b8c891825d1452299c53883251dbd2fe67288f8d059e47ec138829f0cb212dc3098e790b822fe2728c21f0cb20a7c281807f05d212dc35a8f9b0b823f3c7468e9104ba0db414087a910da487c4c642d985b23e340358e51019d39e6021904d0ee218542e0915a9ca30b740f581291b61384e25080a09b630a7c8a64d31a5c6027a16cc50300d60a7c32c8bfb096e340c04f82d901992fee03582dd019a102c1854bf9843e3a4464e832319a909c695a8270965712cc8fc498997f22fec1b449358ada15fc2af47338d8615b2319c1c521c913c62a4917485b304a40f54271896e3fdc14f8e790c66047c01e845904e20b6c16e82d90cb242ec30942d9813e3b3489183190d021a3c5ce85ef131224d4118896284e30a7c319803d04e2196459542718c66047c03580d109e20b641388d8d0e66358a138c4591cf20a7c7668633023e01ac06884f123aa027c09b8e85007a37e40cb80b11f9220346988db104e249947094db180d603440cb80b11f92) (ReplayFast.packedGroup 6 0x2a3454a8aa101f2192c53e8f8385a63c821cac0dd224e299c5df88d705820ba42838395171e2e7424780f91fbd0e568938a6701ba2efc46b82c1069a0d6417482a306b609dc1ca8b6f1f063a840b04f8386320c7c476813f164601340e08112872b087c13b82e90a0e0d641ab848f01f24dbc16f8395160d235e5df834d06b203741748a670546449c34786810632235c546892b127a08c44a38a650bdd235e5df834d06b203741748a670546449c7c18b8f091e299446b8b9d1fbf2bb49218fdb8c960b4c8e54f8384ee24aa784c48f09752efe5e180dd224e299c5df834d06b20ba4151831b06323c2420e8b6504ee24bc1d689309e1303748938a67177e0ba41ab834d088e0d64151831b12d624cc1c8827713322d0a5dfc2e906ae0d34223835905461a3c3408319150e2a34549841d128207ec51b897d0c7617ba5b5c3b91421272638483f0934b272454948d7869a0d6406e82e914ce0a8c89380a30a0e0c741ad831f01f22dbc5e68b8f152a192c13b803511ae4b3c5e28077005a01340b08b23027e2692533c0dd05d20d5c1a69189088e449c18d8a6716de2ee420e896b13320e445a84a679d460374174850706b20d5c07c82df0146013c5b58f3f01ba0ba4751850701f201641ab834d2312111c5df848f150e2a4c53e841d14cd2efe06e82e90a0e03e41ab834d088e395c18d8319129e25444a983ad177e483c57c4e5785a62c325b5c0dd05d20d5c1a69189088e449c1ac8453099a008c36a8b6b057e395c16f8f0908a60c6c18c889b1132227c44a83ad05d60bbc5498bbd006e4b3a784cafb178a2f3454a84f71c9e473272bc0dd05d2141c07c80d116de2f345dc82cf0c9645ba5b5c04f1e8202ea5adc1af1f692c862468fde963b192c9674b11889613cc8194ad9891a467a533c2d312a528de18d8319117f25844b583b513091f8e554827717410e56169892c83f724cc1188960827b036c1ca91e881bb07ec06e8b830fc604f219fc0a3117d059e051845100a23cfa09ecb0d027a40e40b3413d82ce28dc033833f14ce00c4246813c94cf299c541433f946e019c0b384f721ae0cfa55dc48900c5299e7da818921da02ba51bc167146e28fc541805b21da3d2251fc35706b607bc3dc4a3782ce28dc3a8833f867e43647da433fa38e2d0c19f82af1e9e2d3251bca3f02ce395c3dc8f0516a211640318a37090e0a7c1c947b986360c7c3dc4a3f9cd6059c05484f706360c7c5a980a71f6a2bac2c1818903662c940c380391e6a072c3ac87550eae030c797876d0f1e01640048abb178a018c2438bc5177a2f7430c8a67026e43c45c982cb147d299e7ed81fe946f1a3c340835906ae0d341ad85ef009229b405392a693570ac419f4983843e246e01f8a6682cf246c0b3899909da07b45ad8b1113061d143c989ab150647ac3638b4d1686087c01f8323047217042e58f8316a126ae4cc805b027e467c9238487252e2d424c1c99909ee39ac0e880a322a2405c5a988bf1505246e0b3835706b60c6c18f8b1d156522fe0228a6c82cf0d5c1ad816303ce073418d8ad102ce246c1c891eb177d2026158804f1011059e8f584ed0146073418d8167008a3a8448d86c714da0e445c68bbd1642087c01f8f0882cf18640e684f713560e44549805b202e1d7c3b0874902ce22fc0e18b21027e44ac9238487252e2ee245fca9300b6073445f904a82cf0e440c58167164240cc4c184490a9e2ee24d5c1cd0636246a3f1cb8301ba07ec4d58b6b0fc62ab40e6835706b6058c0f3831b12360e4456082b712291f8e81c87e3001e29f23f1c18d146e2bb401d80ab0eae1c143f1911b15b140e60c69293015d3ed61ab835b06360c7c78dc1ef02fd395e1ab835b03dd2dae06e835706b60c6c18f8b5f163b160c0f78186946f0acc19f49f3891e011c55449ab81ba2e0c0fd82b923f626ac58e8a37069a0d6c18d89f301d604fc0b08b6b2256299457c839113592dae4cc8b5e93e727cc81e8999162127ce1ab835b02c6079c81e831b15b2073453289f3164128de53e831b0632299481e8a93150206645b58a3715192dae81e8a81008229945498199063a0c6402790cb04b206c42e08a8308be073406d839123ea1f9a58ec9ab23f60ae418d8319090e123c32c8a65207a42945498a81151a066451bc323138e28dc0d88391150527ce1c889f2935747ec58e84871356395c54a49ab963a121c72b848723f60ae41a6835b06321964532903d214a2ee45918161171e0c8c09f89aa963b47ec15c8b1d15f62a5427b805b03a2405c3b08749207a467c5914b49a1d6202a58ed1fb06b20d6c02880a308a22c7479f4a3f8c421a3c340831904560c8c2e585ef147d07b602681c303d92c7603e8abd80a244a254bc31d06323ed2547c6210c9d0cfe148833e94c74da4440d08b0fe9037606e8b829023015418c831f0062153408c811b026e062484446d58b562a542468bc48b57123c54b42ad8e1e0ab21a3c31b06322a0c5468a9301bf0c8c1c8895e81bb07ec1ab835b102207ac06e8ea101be073c5af40df94c602841a6835b02c223ac09f8b3881bb2d7c5318ad1001f15e40e785ad09ea00c4113818d001e037c06e901d0ea21d5c7e48e6910060d1c3c7880d06263c1c2d586d5040a465c1fb86b9091a208e44088230aad29be2478f1e94c70284554481183f6))) (q (q (ReplayFast.packedGroup 6 0x155441f83671d8e08bc41b814485cf14e41b342df8b564c9a0ebc0a5063a0c7c22992f282a303740a88015005e011c02481d705be21d417342f389d6170484142e7815a262458684f705e6121c3aa87eb0ea239ac3ac87c101260d641ab831905ce2ed416982f5018e0bdc0e5841b117614d40ad8463042a1ee40df8a69058608c451a4875802a00bc023804903ae2c3416f887505e522ee049815b0ae521d65da850b06b20d5c17382d312ad0bce27b80ad0eaa1fac396845f0b8219244d842df93122b420ebc9890126075c557815b096e0b7c2448b9f15890b7e55c80930632258c47a832301e62b040df890483af2ce404981d716be024c348835b05be121c0ad82f30a06157c2b842dfa43614d416f82f390ea3d5216fc4cf22e905460498151159a2c3215dc4891541054615d809302a20c7c18c81b902250aee06e898914be2b4415d835901820d5c16f83ab09ee2624049803d015a1d643a887c11cd6237c2438bb505a60314063805902b601fc04e827305e607dc45d88bd1e7d29a68608b4291bf0d64060835705be2ed41698ba114d2128c46f8a6c85770c6415d4a5f81ba297c18e83190bc244fa534c09314d22b14550d21b150f14d4538c15b205129a602180931cea1d7c3b087e90fee117493185350aa6299e0ad84b70ad5297e060898906b20d5c18c82c305be3dcc5d38b89127926267f2809292b72ef45c98b2501be2d4a476c0a101f1168618d8319056a168243cc1a714d11c262738708868f0d1c540482f89e6123405688118ea21d543f9874908ea021c2558553026e15c2384c5df20f5168621c83e884bb498c2ce850c8103002c04041fba67e037206fc31b0632037a0ebc31b063e29c208dc5df197503761ac8357069a0d6c4c440938a0e0d641ab834d06b6037417481fb0126029407c811b16fa2f3422882ad1542075c79f805700aa2e74151825d02c209dc09f88ec83af07ec08d809301ba0ba428380f9179a0ab45508b7d14be016403b8bdd091a45dc4088b308237037417481fb0a0e024c07c831d0632192c384811b055a2e3c02481d70eb23cbc14c85a083af024c08d870901ba0ba40fd850701f20ab45c78ad709a62dbc52f80af23fe06240eb8b508237037452f82e903f6141c04980f906320c7c417880d1f9202bc8b58f49015a06245408a95005e153408d482f81ba192c95f80dd05d2141c52f864b03f6024c07c80a5105e114c03b91d51e7e0b3c01780ad0eb21f0417a87e300ae2f4a417c48701ba192c43c895b0e1203748e68fdd15191c2606e864b14be471c7e4880d105e1c248e692c1150d1c26384809301ba475452f91c71f922034325895ba5822dca43cc0dd05d207ec283809301f21b5490c8bc4905f037452f91c71f92203432582e903f6141c04980f9055a4b045b7470994be471c3ac8735166d0ab6052882e8127024c06e82ad0e120b4c55647098e122b9c43c880d1f9202bc8ff81891f6a2b7a43cc0dd03f61c24583864b25822b9a384c0dd05a60ab606e82e903f6024c1ac835705be0c644a7893b05920eac163822b1db2256a0fdc70914be07ec5c180af238e06240c68879055a0af45a147098e124a745c1470983f61c24324868b06ae299638a871e812b0254047802c94bf024c5684a379ca618424bbc03d21a202b40c4920291af00dc72847a5a2d20bca1cac48f232d0aee15e85e11f990486247812083f703741748357069a111c83a40c9891212ea049c395067e449c06e82e90a0e024c06481fb16ca2dbc5b98ae709e621dc73582bb10162df4325815283f707ec53281fb09de0374174835906ae141c89383950126032416f834d088e1e941698aed057e27ba3d2c2bb177e2e3215dc045063a0c6415f85e104b107ee28380dd05d2449c1ca809301920cfc0228357069a0aec0fd844711ae13cc3d28bcd17722bec3258955883a0b4c0e892fe91af0ba41ac835705be0c6c57f8bbd05a6297c4cc8b528f4b0c7418c84f314ce2c1c57c864b02a620344098f110f8239f47f385c1204d0aee5c78b93173a2bb424480671fb507ee022831d06320aec78740c9808a028c1a6831b063201ac7a08f3f24ea02ec266889b11323d4c9b1889f075a032407c8b8f25d62ee2064cea324522e32049c395067e011489380a301ba0ba41ab834d06360c6406488d7012601ac79f922911362264223889f075a2ef424484b71141024e06e9127072a032446b8043067e024c5b98ae7091221dc3af87610fd21fdc22e92630a6a154c25b856881270374174835906ae0b7c89383950192235c19f834d14ca111c04982d312a610745de8489096e2552049c0dd05d20d5c1a680c9224e0e5446b8a65088e13bc19f804501461a3c3458681063a1a4418c831f0f4a2be4244841d13de227c51b8977005a18ec04981fb12f927be02280ba91af0ba41ac835706b62dbc46b8afb05be0b4c0e88f2116b60b040f389ee9e432dbc1748357069a111c5dc8bbf883a254a46bcb6f008a028c1748357069a01ac79f9229088e2ee420e889e819308ac1ca833f008a449c06e82e911ae2dbc5e68bc50c3213cc0648afb00d63d0495e40c9843e0b4c0e880670191235e06e82e90a0e03e446b8b7d17ba2c1c533c48910ee39ac405919691af192c25d8f2109120b4c57f4395a24e0374174850714ce2efc46b82c1072a) (ReplayFast.packedGroup 6 0x26dc4dc89df0b4a279a4dcc59f0b3a278a4dbc9b9136e166c4de50ed8706101c19c90eb8cf60e8a86dce210c9638fa0bdc4071d5e083c0f7817b088e01d4050802d00a60582757c2251d5d43661219062a1af04349a150b9809e4bb2852c15b2299427e0ad807109424812844c4b7211142760e68f31235942267d68ebaa10f12247aa5083a1da3cd22c3c4c70b0d41ee38381e4a0eb074497350658cae3e5a82fc03d200a435251ac061027e16b451a5055837a4612820c03721723d2281cc4f71c9e481a12ec4f70fce1fac73587f3101e09748a850298caa3e6a813c5cb08c53fce32a87009fdf464471b4fdf8e0e163a7edc4c923451bc634e921f0de2218a380cfdb216e1c042ee863e9fb7190432185dd0ba2427a11dc035010908d611d800504693f4e1c8881f043e3f4c8f44f6783a23412114c5b904510aae30c821f0c5a3d9c1554d959c6e0e446ca4fcd80864b4a7d2c67b0d0e17ba74cc3f707f2254208bceab081e045a5dfc1c11d31161e75583a301c2161c5df4f9d86ba0d3c1514f739f923bdc7b94f8fa2a245f439c4f73901a1ce27b7c18d1e621d4493c4ed3839e063476992789eab019c5a44e67a16a399c7f84f3f80c228d2790c5f50f713c3e32b8fa29def088c3a84ed781b6089a75dc09f013601bc8914e9989de0b0499b49578d0e1a242af83630bf10e061c0931884cb09944ab4e878d3a3b5c90f4a0b87f20fdc5054b499692465a737c44b00c212347f74e51a1aa45f496044e989d249d2669c03504ee3a1a598c1cf166132ee275911891e30ed44784101a3d60402649c0391d310e260eb8388893b112c24e4bed8a922fb254bc20d26c51dee019877a8b571eec2d545a1837616824c9c0e11325161602b8a9681cf16140734ab5807a2ad225ac4b51d7507960dc81e497d70dec98e4b7781262dda5eec0dd17d52f3627d8ff2845b00fc1164bbf814e44425d3c04120a92e760cc92dc86674c6c1994b939f92471a5c4c27725dd2e0e13b8031238e397c3aa800b26052046408901c8f9701540aa854d0f952df609b918096e7128477b4b6589ee016c8bf927096b7123427c85791d32214c3a8859d269d2cc688d85ad031604fc7c745258912149258ec03d091205ba583c13720b52bfe0388b40910712dc4414afb895e3d6a57ccea311d92bce01a827701112bb62e891dc95cf09dc90b4adf8a1e45e48694acd8956184255cc6eb14db11146494a6989ee192c727850e94bf46dc07c4a5784ee2c7251ac4f3091a464a50ac4d10c7927ce0259086939312d47ce49b1803241024d2c949129a189c4a3499f9b4a074c69249898042006c04d495b852a0b824abc4151f4924de3fd886a88c700f48328462925b13ac2c181a722311e9616987a510cd241622980a30362160c07384db23c244cc2dd848091eb160c0d6858c917b065c7698f3490eb3adc0dc8151228a079241bc033106d20fe169909c8faf005423347bf839a45420dac1b520591ef635d85b123691ee630e85be852b034420a80ce81cb012412a8381052a3fb407245ab8a061f5a2aac195016112e6298812f01d10f0e02791c2820306c42c184ed1e9616441e1810087d3016c99c4345926e24cc177892c863b024c5e4430da38a4da216fc05705262a5a12bcb0d01ba024c23c8bd301260c6418f924910f22ce48618b5e83f712ac2b9415380ee140c24041518372055425c40dd83f603745e940df89ee3f8206ec0dd02a2054c12b8a5701bd095e049848f1fee2aa20a9c0dd02a2024c0a981bf01be17042f0809303124344247830d007a02ac3aa87eb08c614d47fb8a8d043e09c4540815513e6334a0a9c5c101ba054406f803d0126054c12b82b3015a0b7c3aa848f0fd60c3423185351fee024c18c8a8d043e09c49438a8084af024c0a8844504ad0c367fb8a9285bf03740a8873101bd095e06e81510cb2024c0a9831b06320c3414f86051286123c4d2415386360c6421c82b707d1037e0a9809315a243240da81bb03462ce45e18b5f01be2e820a9c31905660a4c2f0825282a303740a8815304ae0b7c7518ad085bf054455480dd02a2054c3248257091e17844d84259893e0d1212bcaa904b2024c0aa825715a2024c0aa848f06320c7490d4259955200dc247834d06b20a8c324809306360c6412c849f176a184c2e0845f0fc62ce45d087f1142a1d6c19180ad17861554568425995520d341ac82a3176a1a3c1ac85f9006e123c3248ba117ca3a247b7860a84af0c6418f804d2421054e0a880dd01260c640a982570b82096416f8a8d008616ac53c80ad02aa1d543f58463063b14d44cf42df891e00dc2d5887484b3178412bc31d06321ee4029825704b209cc15f8aa9091e00dc96782df264e2b1216fd2d103ae2bcc72b82de8f73024c6388093069a3dea2d5c093068f0c6418f804d2521095e18e831900a6095a17ac4ef1d4d0b7e17a87bd0f7e1f043d6874910260224287800b1cdd054e0a888bd0b5620fc0a888bd02a60b7c568415382a2037445e85ab0f72024c8098ea311be0d1c0a9895a91bf06ec95c48bd86b22d5445d883f95522c3441f8bb49177123c5544875a5ca2b4241fc4f700b648da3dcc03700822a022aac1bb058227220a9c4f302a620343f4845d08be1a94407874910161fcc224809303e60184967936923ce4dac1bc871304c2)) (q (ReplayFast.packedGroup 6 0x487c43187c30b0e280c51283ed08051a0e2c38a228b7b1f3c3e8886510f6487c511871d11e228ba2d9c3191426161e21e8bc287fb024c0f9831b06320ff450883f7142e0ddc995842287fb106c04981f301ba19241b583fd07ee108c3f087dd10ca1f3490f85870dd61c5c31588db1462100642183c50801161e18d831907da2f0a201c6a3064e08ac16243fd88360c6c04981f308060dac38b8a21143a3b941fe44c986360c6426483af16d5132618d8319137e0eb44e044038d160d5c38a8722841b0eac1ab834d06360c6438d871d088e28cc50f8a1914560ecc4e2820d0b3e27b21eece7d1e26219a1edca79158a2acc2258f7f10690f2618e85a117710e0e27b90f2866313dc41f424f97f639f20b5ca9515862f245e28123891a00c40b7410f92d20eb44ba410d8eb21364797853521be18ba072c40302461f1a065c7ad043e40cc009809182d647a2047c08f01220f6c1ee83830b1e043c065408f82b6023c2848586811f0e0c04885870662023c127824b01ca10b41ed83c907ba0c6400f806f00d63fb459a810d1e361b0c26489b681cb02441ec80e489b300f45a344c98b1e159c04d8ebb00de13642644587811e0e0c0ab8eca8a5b1ba47b644d989b206340c88b1489b32c4c0cb8b3e899719642f744c9904e2adc0c58ab0897316cc454447197d60dec77344258d361b121f0c4f7091e413a1c0c40b03dd0cce2058409047d0a16245811e849b13dc56f418381f2387a072c04524a9023e04883db07ba0e0c2c7810f011e032e21e8160811f02441ed83dd0b1e440c1ec8049011e0a14126408f812210f404883db07ba163c8818049021e0f6429f85670196136426985830b0203a40478332819702441ed83dd0b1e0e0c08785670a7e15142b18b352206032c1ec83c90632164426184cb098a132426f86e9070206140c1801f004e2a2c20581ef08fe10940728e5b01f22f2c5e38b710b5a11c21c0c04901220f640748381066719e41994381898a132c047c049011e42fa17fc4b901d214b42b442439f5e2d02083c3650fb5032e04883dd07b2041a05ac48f0e8102461c180cb01220d7422380b502aa1de20fcc8b3112a0bb444840bb85da254205ac383019602441ae844704223b82048c0b5012202ec12181f908162cd417e423f80d60332083c6550c7d02ee1089316812302d40839331014613b417f821107ca3ca408483810cfe4b8c024858b09a6024411f8241017502460388091164d0bfe75088e0817f0b1405f417b9c6a31b42468e2e816b07e420580cb02f64cc417f84c70306061c794810907021ac497180b522ea0b241f040b5816a0f8614c8a8a85ff4cc417f83e50607160c2c542ff82f607e42058bc085fb242447b859f12210a2e261907e848706240fc840b02f6090c145902105fa0bfc1818ca90336365a181c18f032a32da17fcdb31bca063466a42fd9d420a2e0c488e084db002c3da426b8b5a40e2121c43303f30e0c06584470d0607e211fc38321ae00b4971804902c1083e2de849f0bf1072620581ea820f0e0c0838586821b083c4ef40cb8cc6032c8a2871f07063b04218867b0e29032e11581c9021a0ba499883e101960a4c46040cb84860bf40aa817b020e07244ef80a501960e0c18c90d721b208fc1128ea50cc625ca121c0cb05fa0a2c2b283e10456041c0e4810d05d24cc414988c104860c0c86b82251189090e17f826d0c16221c12140cb85260bf40aa828b0aca041c0e4810d02f6230c1358b35136e032c4ef48c3a66204340e4822b1185231659a89b691870ba447c48c191862334460869b04da475c13088ce9183231c46189e311990f8617e81c9021a0a2c2b289e513c20f8459a859b13d10f86086817b03920a2c46988d10aca27844f28155020e089486b807513be16744dd43039196234446089e31189072618182110212072438692e287030e0c4de430382f62bac17ec28b0706111476e410d8cc60432126c22504a904361c1824d021a418c358833905fa17942f0828b090e05ec5758ea1088a2b5454c811f1776066c5b842fd86320e0c126810d20c617543588fd90672041c1458189266215942c7853325d109be46b9196849b062499882930702163a086c973070604340c493310632163c35693191f7a0894752410d9b261314261830305fa0c04486818905164cc41c1858f11c24c64086824d0482435c048849f0c1609bc1f0807d0816034a6c9cd9303123b86998858e9dbb12dc0b04d9383120e0c98c8241049a1de4356830306022434998831912e616347ed84d31fb216fc1378ea4921b1364265818926621632483c25f23ad23e647c890711fa24344f1c25f13c519e6360860e8517198c14545b3899216ca183cd931c690a2e18386b10cf20c64309843105150c1e1c18ec10526184c308824d04da0c1a757c6bf0e3d277e20589de966b1afc20681f884db1024360826d03f1277e78d81e6937b084408481608d0719e40aa83388b0f0ce433f80e884df09a4137417b8706101c0bd90eb1d8109be13790d682fb00c48d5417b880e3b841c189bd0b0e0e8c341817d004605ea3f2cb350d2e277a0becee10706101c1d189bd0b0e19ec19c87e502fa3abc99890d7098a164a4f1c69b23ad277e76e86c4937b43ac7944587a1da101c2c3901f1d55161e26784d30b0d26e620383a2936f) (q (ReplayFast.packedGroup 6 0x12be2d081910072065c6cb81890b9202b47e484af1a0d172628380f91b4a39cc6dc45a1832e06446cb80eb031216842de8dbb023e371a2dec48f1b7516ce79182148b4310e415b870f0b0f29cc9268659056e41343b8861f260e4c8225cc70f09710dc61b88e868b0b00dc8ac45579f3a3f4229ec6ad0671132601e870f217618f2084c10925c512d625a88610d6e199c33488230d7112d643e88210d7219bc2ab44af89ee4d1a24ec29f1cc1113e15c89d4819700fc065444d835a160c254899303dd108e03884a30139107e246908e880713d4247850f0803192455343ff8a0e297c71b43ed80b613dc01b848f20a50fae0e98ff10af2408a1f4c9911fe10f9e9788ff087b70a540f543d7857e40f21b3c36726d10f2625a80f8878b122412e43a1867a48f21ccc4af1fb90dd602780b883eb0ddc0fa91d086b7199c337853c86af05e478b4347826a48b20a3c1270a4203dc2ab8ed1028d0c7e1eb86dc861f0a7c75a42df838e4ae20f3c07d036e0c640f381511645079e0db807d03ce48ec5dc41e7836e01f40f38ac310f22d4464987511cd206441c885791f31079e0db807d10f22d440f68bb506360c641e481e7037a064c4eb8b8e855b170426c423d8916018a0dbc515036e03745f8410b821605820dbc1b703db05ac7d141e790122ed20dbcbf1176a024c23c8ad1176a024c1a385a110120c6c0db8b8d163226645a18391032606f448041b7976a024c2d0816902d6087c0db8a93091e1eac9b782cf04e646f20dbc169117605fe10f85cb0c321ecc7e68e910fde0ed4523416982d23fdc5da416981262fc40b58f9680fb3c1403e816b02cd01f65da82df00fa2e82069c619093901f65da807d03ce2fc416f81ed01260374069823d015a1d6439a817f036e05a20bfc75108963e1c06e4169976a024c0f980dd02d60c3c18c8a75043e02b430c87590ea21cd459691e9059e0ffc1c88399177a10e41e2830b113a113c226889704e60dac20f8e5f0fc2172440040d386360c7c0b481db099e05fc0698189059e02c49ba8758847b037454180ad0eb21d4439a87f30c322cb416791d516a613d4225848d0e7a479c2cb8f1c83cf2ed40f388790479095e73683e8847b2ed403e825703ce2c145ab8a9b00fa0c6418f92491cce2ca20f3c07d01262ddc54d8b0503ce016c0c48a3f16ae08f43a8901c847b39ac73487bf06ea2f5c8038b2883cf024c5828b7706ae0d6c7da8b5703ce06340e688f683db00c401d8a8c82d30c6c18f937880fb05a403e8ac9094a05a403e8ac902d6147203ec51500f9059e252851c80fb3aa40288b7700fa028474f8a9b101244bc15a8b9917ba38d410f803513322d5c1c891e90f5e1db442381ed165101f655e816706b20d6c03e89ab17323a7c15a8e3513322c145bb835706b60c6c18c8b5703ce07341c889f903da0c8c594416981263aa456840cb81b6087c81a80cb0e5e1d7c3d780c302d247a20ebc06720bd06ee2fd860102a506de0eb91d500ae0b3c5968ba082d7198c0b541b585c2034a0b5c66117e206dc139864906b20d3404980dd0bfe180c30381b5054606ec11e815302d60ab480d8a8082d7188407c8b23068e05aa156c6491eb6406c59292cd155d08f606e862101262aa411e8bd31eb60e8402b8a7b08d2130c1568f40847b00dc1f341bb8c9206dc2ff86030c0e06d40dd8359069a0a8c06e862104e60d6c1ed804f14f60fac36a823d00fa03e45e9423d81460c7c450823c87d7054c5548bd300660f9e24792d116190f6e1ed815307ce29e45568ac30066123c96843e7807245ac3aa874917a62aa4586848f24290f6e0b583db163a2f920ddc359036e0d3432480dd0c4217fc3018607036a0a8c0498f5b0742015c53d846909863d04156815303750f6e53c8ac500664b3a0ddc64906b20d5c348835b0abe15c417080dd0c42024c06982c90416076c0dd86eb0c320f6c01c8f3c855b1a2c1ac835706b601f423e82c90ac61c5421e872307ce08620dac2730532024c5d082ad007e00ec0218b3915a206d45e942ad976a03741f58bd3055a4db4586833115a10fae8bd80dc836f2fc40db90a5012506de5f88bb5036e19241f583ed15510ff6268848087db09dc5d08b0d0b0a016c5e9848f1cae472a1f5cbf1176a06dc3f180dd0c4203e42c28bd2841b195407c41bb86360c6421e83ec836f06dc5d78093037648ec70c41bb836e0eac200820d175e03743108093037a0b220dbc64917e2024c06e862107fa06dc1d581bb045608340de82cc841b0c6c18c8a0113fe0eb41da820d140506ee0c480dd0c42024c5d0858517a603e40dd81bd15a106ee72b8e96836f037421181b70c422e842c28bd301f2395a0dbc093178610f40db81bb08060374310831b063208ac5688b39058e00e41f58f3c88472f0c264809303e60d641ab843d05c20c6c18c8a0d13fa282c504836b07ce108c50787e10d461f1419344c981ba1884049835906ae08ac26481bb05c20b1c4fe44c99d36024c0de8ac08807186406e43fd81ba100430c83fc88030c6c18c84c91386083420083b5076e26fa200c31b063228441df89c087fb0c6c18c83fd0802286c508871b0e3a288450e8a1f0d9a1a74989921e88030ff406e80930b6616f420186490dd61c7438b862b11b21004513440387fa024c2d980dd0c420c6c18c868306e2) (ReplayFast.packedGroup 6 0x1ae21adc2e9116e198c45a86970d8a21a4428864f11650d2645988ab0c4e193a194c3490ca6474c45c4231916e224433188b3116a2fac34b82e90e521c7c21d84410ace221419488a10ca6475c11588470bfa22ac11888991d821acc1ad88a2908f22dc33187290e3e22d434b82e91122194c8eb822b086222cc5f5886910a21144305864f0c4220a67d287148ca7115c229825f04c2225472988ac865322d444882e9090e477c194825f1129159e45b86630e3e1ca42228441005600a400e8023114e224445988b517d6218c40c8697107e159445083290a16225412f8beb10d2214417486530c421a5c8eb822b105115962b38565114622942ce927f111e03ac9c5484188ae114434a869f0d2e17bc473483f803a008c75e48298cc6134c26284510b164c442a39046863f0dcc1fb83b1063d10861fb83b1084109c601f827086c310341b046f5831a1bd2413c037250110e630f8438904706fc7a143c981420f22410c0a118e5202601e845e84d31754855420f84d2083a0f3c1b703cd20060188bcc8fc71264482408180020202263c4c716051f862bf8faa8fbb13cc7f145198066146203dc87900f51f6e0c58f908fa326645ae47cf90f23ffa194c45708a628da079c3ab1132224c19483df01e6222a296c1d31b2d0d8626a84d306c2101c29647cd87a63d5a3e3cd791a9e063c6ae47b78c32019c825434180760572141c3790f6d09fe141834104fd1b5e35f86d71ed91d4e018848d0ea5079e0f3831c8f8b13ec15347b980623c92133c2670bf11cde359833c85ab227c45b83bb1131075613a827b006e0fb422f806709ee192c8e68737061a472c40586bb0e260b54735884103aa405a3dbc25f01cb03943cf827c8f6b12247b991e28ea71d4c5e6438ba31a0e2a3d5c15b096e48123c2c21f04ee39ba3bcc03d235d1bd6006800b1cd239ac37a477380e24a123b8c19d0f091d06272854524e51bd60e68eda8a67005400c85590a66133c23f46ef9c420b4c69d466d929224ac176893a8b9f0c0404f435b90c6201c40c88691052192431387290dea1bbc1bf83ab0cda0d6c2e780eb04560cd238ec1e7036e01f45b747178836192417883448dff415c056431f85e210820bcc17908220c7a37bc3d306ad1ba612292c68dbb08447b446d5870a0c0422346b987f21082356c37f07b2111a195c13f06551a6e2a2858e8d0748cc057460f86fa183a194c36f065119be77a811d1962062c651460f9dc61ada2edc04321f1161e7868b3c88fb06b4597442f8caa10ba21cc6550dee18f2153c2d3107e18640028001054e399443342b78d8615c20afc2bd02bd096e2c086d90b2507ee2a48772832305542a681fa82bb13dc6be411d831203ac0cb81910072365c08e815d04b61edc62082b7187211f462183310872303c07c8c3c88fb2a145418668887302b43ac8f2f049f192c12742b78e160adc6218479187a0ffe2a289ca856f10e415b858684b705740c88dc504b6065c0c88ff71b2d096e0ae81970322365c0ce818904b611f41ff80f90bb5181e26184cf1e85176e2ed8e370e1610f40ad84b70ae23bb439184190ee9176e01c864b015a2c743aa87eb02b612dc2b9853522a6176c038905b1b41176e1988d008b67172c8a991e50c5d1686099855e899302b478c920688fb06446d6440ba14a077c9ad425b831206740c881971b2e096c1ffcf05032236ea156c5350559096e6d9862101ba00e425b84c909123704275870f0b22133c25785c882bb04740cb81911b2e0624622815b09664054595821908161dd42b8411d832204740ae8b8b1a0d057608e83ff032e06446cb819d01d606245ab8cf316b238d40ae870f139614d42a28db704b636f490d84870b91096e245921a82bb2d645ab8dc304b610e423c8f47042e2f9c6db815d1ebe3ccc267810684b72d645ab80f908f904761ff81970322365c0ce80eb0312047471a825b214236a212dcb5916ae030421c825b0b42370c275870f056e078c4e58a730cfa0cec88185b28b432d645ab847908fb181c6db425b96b22d5c157825b1b8611e46db84e500ae15140f185db24d9096e275870f212e4b2c2c8411d832206746d981890322137c08e8b6116be078e57b8b1b0a7e1bea08ec19103c604742538683032204742ea84a71b7606240c8811d03c600e412d8fb10be21d4c3fa85951b81096e7ed85352435078e0c481970322365c26f84b109fe12bc0f1816b0cde19f408e803909fa17542fa85a1242611f42c685630c1e096c21582150396401480b466f8dfe2bda08ec1911b4206440c4866f023a064401c869b00b61ab46d2921b01ea3b7a356c0c100c636ea34dc05b1e29047608e8f9e8cdf121c3378683023a3de2341cdbb09163702337c48709fe3de2333cfd9226d12be36186c108f9100e21e910487ff064401c819d031212bc201866f0cce36bc24783ff21ee33f2337c191033a12bc0c48b4d169e19a684c86552309100e3338daf0cd2100c71b4669a36e192c6d14403a2da100a333cb4d169e181e7af857f0b021802257c1970322365c2578545247d18067fd92ac8b7b04dc5c144af832216f425745a1899e135c7ec85f50b4216fa2e4c4eb0e1e426457b85910bea133c3dc85a180421202257c1970322365c01c8189095e36ec264c70f09d6272c2c8853509ae132432484f521f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x357213ac48d09e60c349678275079d0f4e8ab90f8879f18846f6839b9fea0e6c87c43b99baa0ede851872d14c609cc32485f115990e9668a838581f237aa1bdc0f926a209746854371806a13cc2468507063e09dc3a28749259e203c325850d1bd603e41118d1486d7192c6fc4361806200dc658435584ea0d9a107c20f0c150cde32584e5255a15142e085e30ba62bf431741a98ae606a42b843178142315218acf570e4d0b5618a83170e5506a63578fb2820b070c81e80a30b060412048c619043e1ecc3f787e70e6a1cf4048872a82630c8c928891a820b0074070804d035206044c981ef22c204a409890bd066e044a07fc2d51c46123c6324003820a000c07f433985863fca194c1970b5a4b12193c3bf12990c7e2468cd2863700e408e80b0863301648414301879e4cc2178c0a11c350bbe02d8b4885cb123463d425f838e3d0a124c48d05c9091601d9078846313cc39c917108ed07f6405814883f300dc87c41f584ee16120dbc3531f4105e629087bc8223178421c410b835e29aa079c6c30ad100ae015848b09123202015cc7d091e390a014c6490e3d008e1d69324803b042c44f80f30e0e03cc015845708aa1c0c37c8029113200741d6889b063605e47618693111e22e43618022803b03cc381870b08a20072015c0f309a61314228888b0b1a1aac3858707005222641dc801d803a2ee471b816b036e146c459864b1c6900a607986f90e061c2c22b845506321a4c1aa853d00521524399402989a613141f28ee880471694452401d805600a400e8023114e03cc36b825e821703cc015801d004600a438c81f881e7091441f80f30222091444888b705e2225445a837b0d2e1adc431886d100e1cec177889f0216222c1de81f5111e105439186f30d961c52085c2451122044407988b705e22254177889f112622d434b837b0d6e218c40382310e460c043e6889f116a226c36883f70d42473c1249139114607cc0fe835102150c061d583b11eae226a177c0f300560074011802905dd0bc6015801d004600a4175889f05df1c6c0fcc8b903f2229a16ac48b0875044645b8245112203cc015801d004600a432a88b506f61b24430886d10fa1cec19487e5114e044438d825f917207e62cf888f0b360c044524111805600a400e8023114e08ac1228891116a0dec45b8231113e1c8c72a888f0842226c0fc82d50222224a0fcc22b07a63862088c4c5003a1b8c1e783a501720b32079c24508ae1154079811103f2224445b88b3113e0dcc39088b50d9221a443688510e760c7c44d8ec30d620dac32741f981e607e41ec889283f307e4079837f06320914118845708a6111c1ae83610d62441a0fcc893048a03cc177837f05e2044411881f9059a224445b88950456097c3f288b483f303cc177837f022213147538335067207e41158695112a241c45a42ef81e60dfc17742f189aa131431e914b0c850bbe08880f3048a115c2298891116e1c7c45a86531ca61f94305822b20c507e61228890822322dc079824505e20dfc11884d509a613140fc840911261ab41ec914b0c7a0bbc1938e3711360edc44581110b150c9e262801d1d560b240d180b881e703cc45b8385048a0bc444888b511324cb44318893100e0c9c1e588f111350c9e1228891116a0dec07988b7070a226499688630f860dc4193822b1166224c11883f911361b44378864b0a3638d21fccf5711720b1436686210de10dc60798245112607e444c88b70462008c26683f9076a226c37b80cf05c503ce1188567045622dc45988b5113203cc442837107560fe416a83b50dba101c44d43718ace08ac45988b5116e0e14122889101e622145f5886d0e76224c41f837b0462115c2298e1906e218442138721113e394c35c8894884f134c26283df1e850dc61228891116e22d45f58863103200ac00e802300521ca44538437087a1592079c245112222dc5f5886110fa0ca4238886d0e76218c3e1886910a2224c1bd8899046217f470c837101e604fc213889e8bfb08c41d58a8f0589168607c8d2c8acf091444888b7116a226490f886110fa0ca43f2443b8912319a1fcc8b711320efc445436b85de22da178c89111660bc444f4249804613341b54245848a092411884091f290f4e1e98892848b091412482310e42105c7ca43d3898a00741e980b9058d0bee07c8e4085df22ac31388b284cf03e486d8e1e8493091438f82450492103417788b68493091445b80230056007401488951166229c45a869708ae114438a867b04ce22b4362886110d220e4428932f1156224c12485ef0c0a1884450850b0c99099e22b845304cd0bbe44f889511660bbc1fc88b506ee1a5c20982fb11350e16351869711c507f6015801d004600a444f88a703fa2212132cb41059909163018245070a1c6c45c85ff02d600ac00e8023005222b445a88ab114e191c4308839265e167c44a859b111e0994452436b92b60b8a122c2310046133412280d1052a3e52122c89f048a195430185ff046222dc45688b5115621041bb86b710c220e4171932f11290d6e70e85cb1c510d2669284891a510c0622a84530b4109164498245113e22dc44c822b269622d217dc3b1234108c611882e908ae114445b8663052622d434b86c510d221b4428873b06920d6c31085ef11261ac418082fb1132227c44a836b0776) (ReplayFast.packedGroup 6 0x2bb21c2c01d15ad0d8600e867284a3007436c424d803a136a016c01d0059091e25685ea812302441b0824721ca37b2123c09106c237b4310850701f22c7432585251a15045e325872c811f0d8c04791f680430a440248509093a36c401082511f5d02466f68361049a0d842798507012237ac1c290cf09123c7c77b8d14812302441b083b90e1e37b458e921b12ee192429a8cd08123024408b8247189a37ac14c83178bc240a2123c361048e09362448091062e018a123c507077a03e42928d1482df0a6473041179bda093408b8507196e091c0b788ed170a1ed468a416f956a1224200816e864f4b1c698424d822e02441268327196231346e580a10076343c03380ad0ea239ac8a881cb0952400c6cb4327849a02441b083bd064e314a1dec48906e3100458e4361822e32da193c4891701093608b82c3049a0d842c180e1035a2bac4c988fb21ba0e8c193894d0cf624f41de857b1d810d866cb8391127e0e9c7568eab080e19ec4a6834f12823b04388424d995e38dc6ef848907a62c72123c11709e602440498a89189a311c6298bfd0912010c39687310c92384a091c6190245045e08b8091049a091c1b08f05189d0d86028913d1b2e44bc27686c71d423c14279844b182230946238c5300ce032a123c24d23d613b43638ea1022e02441238c4f1bce34446f08d5f1b9a011496491fb089213dc6cb8df102fe032c24380591d05091e8f584ed0d8e3a8422584f318aa4b248fd8d97084e0d84033843b091211440bf8b6316ce355c123804106e111466ad80cb1c0910ee6ae80cb1b950d866878d0909120d82213c44b1bd634546b18dd10912019c10f804101b6004c3af87f5101a3b5439c424d849a3c141268051227a365c81681c7022e02446258c4907f23042126c24d1be510864c8900287f30b4c1d242f3864612dc0848962849b13b41269275038e0bcc6ee43f788961eda1f2caf7098e1be4775858c848f122430c806709e6112c0a491cb101a202c16b8f1120661fcc314862b0b2a498c2e185c7048e1bb429343b785a60e946cb416585a613b41d28d97036205921d2c3910af2074c860875f0efa1eb41d2817482130cf408485470ae50bce1db82f31bf229a41dcc4891bd90bce1db8de5008a0b4c43b875f0efa1eb41798dd3057e432c81e91bf0312365c1c88d65055212fc7cc42f390ee39ac405875f0fd21eb4169903f1bda185424480430292117c32482f2876f045c68b43a5801a0a9208bc091062e0dec28381170c4203e46f64117822e0dee782824d8122315208bc0911be6141c62a824d09da49d40e3818913de4b241628d971d4213b46ee81171bda35946f2821f00860c8c24483911d2217041bd81490c9210e433583a70e6e257a1bdc391043e203440587950faa3f5c7ac8232849b3a8c57c8dea82471e744c141179ba63a8c6fc4091812209346f98117006a0184279848d076e32da08bc117024632dc8db8dec86c334340bf8d0e827b0ad492a4091822e093401a81231be60184279848d08963a848f58d651bca087c0488ded00a244f46cb83910279046e73589d2812305fc0488de51b2e0ad40d78e92822f37e40918659022e09346f98061091a32dc7a490a30ea209cc3f993690be20d8408d8dec86c300d451d4117822e37e213ac035101a202c40787e90e92117c22e8089045e20da131c19307cd045e091865902460ae481e84ed049a08ac6b282df017a37940d883231b2e24f41c892c7022e24fa126c275049a3a3c091424d86f632ac13a8df300c2123425591491aae15142b981371dbd03961868263091a4b3c126837901c909d61bd83611be613cc246844b04ea32c41d28deb015a18643a8873d1e3a1fcc2cb91e6874b09d41d28dca84eb0dec1dc812306c237cc13a90e5196d0f66279848d089620d41868ff521f24b3c40685b10b8e1c4c819883b0a4615dc412427585d201842468275196a193c427883d21463d243a887550fe61fac9b4871310110ee66e983a59cf2048a1bdc4ed02461b1c6e943718896097422f845d0c4614d48258e7f1b2d0a0e1419150841f013c15c90a705261784107825484eb13cc2468ff521f2052418692cf0b621a9440782610e921e841bc8826824737cc03084f3091a09d40918371195a00c41d2837b07710e960918371195a09d46f98dc9074a3a346ea43a596da2da428380f90ea6342a1b8c275024637cc1b883a506f7376c246850706f50dc613a812306e20e968938dd486e3372402784ed0a0e03e46858ea106ea44f41e78d58824709d46f98061091a141c091864b06e232d420f90a31e92374417687511cd6491474683a486e3048c32582751be60f646e8912706e10f6627681230c9609d4283804f208a37ac07c8d151d4244f405c8d63079f365c0c483e6824737cc7e28df3024609d41e783d91d1a32aa1eccdf304ea449c1e7c48d0a0e37b46fc803701f24b3c0ea8d1684eb377413a8df3083e32dc83e82751be60c7c3a387e904ee00d424692cf0c9237b422f915b08b909d66f982751b920f3c7fc8dd4879f0f3c4d08cac879f3a8c6e442759be609d41e78ff91ba50f3e24683cf07a719246f68aa7196d0f3e1b0806109e6123441a880b101e1fcc3a491e7010e154c09b816f07a632c213acdf320fa0f3c13a86490e0e374c15f929e879f00dc0198dcb07ae)) (q (ReplayFast.packedGroup 6 0xf8e01f8dc707c606f4865803f01ba18ec7a688df005e1f6c34d8b450cd11a6e18f82770e8e1e543f486d90f0a087c726845c8c770f8c0de90cb007e037431d8ae30cd118ee738827b1b350f8e0de803f1fca1b6a173cf2d208618ec34d403fa24e06f401f804f2312432c7a68e3705ce1c4469c42e78f9a06f401f90cb009e3d3406d82e71a8d00fe3e680db1fca0ba4283803f07c63d3407c802f18f21e1470443e3807e1f3406d8fe507c631e436a8d3887c701041f1878504f634821f1c2e7183d00fe3e6803f1e9a00bc06e81bd1fca0f8c06e8ba30cd10f8e06d8785155619a201fc7cd01ba06f41f1803f15de19a201fc0db037a3f9401f878514fe19a21f1c0db01ba0f8c1738b910cd10f8e03380db089600fc1f147cd837a3f9475087cd0456013c8658f4d18661c6e38d8d828f9b0ba475085070f9a1f6c07c8d828fb706f475080dd167619a23e6c0dd037a3a843e68adb0cd233d23e6cfe51d421f346b3827b184d1f367388c348f9313cc291c44b0a451f0e4108c168f7b00fc38c47b799f2303c30d8d048f3b192c7a2476b9832186c69c47539b7230f430d8d9a8e8700fc89a473ba066360a397c1d31aa51c863108ea10a0e03e46a58a6919cd1c6e13d8cf48e33064c06d821f07221cbc3bf8f9887c3036c01b842104ba074c95980f507c1108603384208c4748c411942e78082019c22588770ebe1d843f480130fee488c22f821f04420b9c2ca43e390ee087c3a141fd806e0184225825d1fe2412c22f8e6b0c4607f20a8d03d02a207941f186ec8e273d540484605831e07343df83910c0a1d7a388c2d3074a36e237bc46f04dd148e32585230a1d0d560e68391031e05b213dc03707da21dc959845f0ec21a943a487f706aa48520b9c03700c213cc32591cd259e43e47fa880b101e09ec35287f30e92479c0b992468de31c1c75786688ddb2fb47918f7a8db7188406e8a850cd11b66019821f063e09dc737874701b61e5491c8dae893b127439c46d794d2369236ace711c111b366958c1f063e3482362cc19182605fc60b46b9982a03e463146b79832032460946b19a6605fc69140e5806e018424684f30a1e472c072880b04463e3a1cdc037061a4b3c13b839a8cff0184019813f0cfe2b62107c659041d1abe60b8b2119d91aae63c8d83166236e2350cd79164231b217dc50705f50af615e915c87b300dc1ec469783aa00dc96846958c960524405844b1f0d19fe3b590e88cf335bc5908c62898b141c26280f8873700dc24684f3259e09841cd4673a08e193633f8547250517663268cc2898b0ba4262423184de02442ec823109e6336c27285451e0a12ac87e8c0b193a12340308ad90e8a1fcc5c391e68463421c3108507198a324447682308ccf199c67245d98bb209bc672826f0ccd19c632a84528ccf4cfc66d45d984de3394048826f198a010c24480930bb2194e2e0864f8caa182a118c2311815193699f8cbc8c6314f462c451b8a3631e2302c77d0f5a05b22cbc4b7053e1aa2291c5792691114e69e911522e909be13785230122165c03384f308961814229912718f63a8431892c9019636ea2cbc5970121191e8938d6e8b2f13b475086310c8e165c8938c7b008a0284964806b24ea12dc71080991b76071c09b8e31083a1f6a323c6051d4218c401a8a348c63449c6c2462ba292388230dc03514ad18168938e0a8a4709bc048908709123afc22c86210a0e148c6308ea1006e28d46b6426f8c3609bc3024629a24e36e2137c091210e09ba12fc4ed04bd11c6244806708e2467a30dc26f0182028c04985070e0e195475785050e52182c38f840d0db60ee2305c7071d5e34f2137c26f012218142838e170462351c4768c848c0b449c72045c589e612240218ff48b4b16b42e2459ba02234ea228cf531f1a451c8cc426f84de16942cd809301221814228459b812613cc048848d00c218142cd919d15e5181638384ed0572197450386431d5e466c2c545fd8c3a3baa2d2c043012216b42d245c786661b522d2c4890e0e1ce440687e908ba117c29a85c10caa19c2118c5ad0461167e79d8f8a88a3165c2cd912708a231ea2cdd07d1c4108c601a8061091a13cc79f82310e7204fc406880b101e1fa43f987490bb24acc8f380890b9a46ca2cbcc211e0a34ea137c091224e09bc8fd8e0b0b5a0a84630426f8122449c04987070caa3abc38f87291a7a103484c8715038e1b7434481b70abe48742b884871c1609bc630457b8e1e0b0491481c7005e18c2150c061091a13cc01b873904623cfc406880b027e1fa43f992b308be0a8423a45678c96333a2b2c37f066914f668d80a11bf5149e67c88ed1b35148e70588ed1a45146e69c80a11c3d136e6a388ed1c81135669088ed1c11134e006891a88e71aec35e8472899b04fc83a44c78c361f22262c48900c200dc79f936901123ae422f449d863e11c6111874488af00648b14455806e1762229c48d00c22d22228d01117aa011427784b700d64ddc7c589ef245202646c2828d0dd238c4891841d06460ccc4b0424b895a012c1254091812237ca21dc6551a7a170488a931509b10dee487885f11fd02461bd8090849715340ab8f2b013e26c41258118884f12b40ab89b1215d096e14c8678803b007412d4401803a199a1e9c01d20a10d1e00e8346812b007404a43b9803a) (ReplayFast.packedGroup 6 0x1d943e08fb71c61088e0ea80c909120b920eaceef0193004c964801303624b6411180c900263a84283846f03aa404c07c82670cf202420eac0c903aa34b2064c0132592004c0d884ed06ea0322173d27b1c6d032600982a1019107e60d8858309da0a242c886371e724372064c223002602a423780c9202608c2064c1d5002606c42c184ed1d420b9c80781f90c9603220fccd390d9a010480640c989e6032435b81f91a350b9e67a8c0d0c3633a20eac1d500260a860d892d884f73dac3b241d588de07547f2871283ab030400981b10b0613b411182a103aa0b9c13d83c91c3d09ee06082230542075417383d5045609ec72042e79d4230cc1868d7483ab088c0ea8a69002606c427685830b1a14d41738e2083ab3a840ea43d598f2004c0d8858309da0f262c6853505cf097491142a1802606c42c184ed0b221c2c16292db21b9088e00981b1201107565348d7681db4bec2b840c98c4203243b5403f9fee30ca009c4ed00261b1c173401383aa03b401f801304460a82107c20f1a910a86310850708de33ec07c8da504df3aa413741d580ce11bc0ea804f05410b9e009803f1b590a867a58b49012107560ea80ed007e088e054846f046247ac7548dbb1b4205fc6d9420f9a9e05fc6a641d5807e004c6cc8013007e03b412e9351224e3692076c4ed05421b1c07682a103aa018401f8ea10152112c23782311e96464475480151b3e34146a98db90f1209d40a4864916fd03b623780ed0122075401f82a1041e00cc266420f9d42083c6a940ed85420754030803f09da3a84279844b037a3d2c8c88ea9078600bc6cf8d531b7209d428693470fd21d0c911822301da1d1441342a183aa018401f80131d4211bc6a582a10122340c56c42a1807e004c6d581bd169607f606e866883ab07f427686c7002600fc0ea86f683fb004c01f81d5054236aa0eacfe5037a30e48648c42807f00fc173870d03e61bda01fc03f08de02440ea82e703fa3a841e484ed037a3d2c01783c323d6018406d84f3089615e481a83d51c090f2627681bd07863aa48f58fe50d8a2084630836783260c8c47f82fda5c60cd41bf821885cf449c0fe803f0026188428385a11c4107f61fb803e83ab11bc04881d5007e18840098ea10a0e07f475485791b0a3a847f291eb1d5213b40de83c305ce2c443a38b7d26d507f66758ea901f235ba0eac46f012206f47f2803f09da3a840ea91eb1d520f0c17380670c4213cc22581fd0af2400c39d875e85cf30ac616817f184d07560098ea108de02443238fe500263a8461481fd007f00fc0f980a908de08c40ea92f903aa00fc0f9846f015208c4027801309da3a847518d7515f61794173846d0a6a19fa0eac03f03e611bc054823109da1b1c0ea420f88de07cc054820f04610756009850703aa060c01f81f3054311bc0548ea304610756009803f03e611bc05482312312181470c403fa24e11bc048803f037a3f9400984ed1d42013c1e190cb1e9a31a46ba8e1f07c234aa01fc46f0122004c283803f0442386415081d511be060a0eacfe50026075463483e11c3d07560de8fe501ba004c03380db0896400c3af81d507c21d0c6fd42a18026088470c8ea111be35d2110d1eb1fdd00fe2378091044200fa0c1c1831a5508860c983ab037a0e444808e591e2e0bf20eaca910cd105ce06d8420807f11bc0488ea1002600fc8c88d90807f06f406e8d75163e19a2009d12709e6004c325850f101639ac40987c1101a1f543d68f11007e07540b9807f0442004c325846f007e02440b98b2105d23a841e44221a312013c325846f01220ba475087bf06ce10747f3818f044105ce0ea84f30026192c287880b1cd6204c3e0880d0faa1eb4788803f02e60a840ea850707b22be46dd43d9802629a468342a1854200fc00984f30c96143c406877d08de446c04842a180260ba475082a107931c846a742a1807e004c279864b0a1e203478887ad0faa204c3e0880b1cd607540b9918908de024475085070f7e0a846768af91af10a8601f801309e6192c287880d1e221eb43ea88130f82202c73581d502e611bc048841d054212dc2cf42a1802611bc01f80911d4213cc325850f101639ac3df869519dd05ce8c4864b0c4211bc04882e91d42141c0b982a1187a30ec07c8fb705a6303a150d1890c9611bc04882e91d42062c3df82a106cf188428386a101f21aba150c04f0c9610747f3822184e639f41c885c123d215f41e04173984630b43df80f91819004e89381d5231208ac0b9846f007e02447508ea31c6e08840098d531b72341423882a0844305cc0ea8ea300fe00fc237809105d23a8428380f90d55004e115806108de0244225830d01b600cc09f867f15b2216c3a387451a72004c3f9924b0a7208841b3430d84563a8438d417382e60c340ea8ea31e0a310a186c1d502e611bc01f80911d46310c6dc83c91eaa3412173c4591fa90756237803f04dd05ce01f86f7231211bc0488ea30b4a38da01fd12709e600fc325850f101e1d247f281f305d23a8417383e300c2148c0278f4d02e600cc04481d50dae33fa0eac64b061a1aec0ea8add07b105ce0b98d4e8a470184279864b0a1e203c3a4862105d2141c3a980f9006e1edc0ea808887c70b9c01f86211fca0ba42838c3d01f229a460742e789e6148c01fc03f07c6116431481bd05ce))) (q (q (ReplayFast.packedGroup 6 0x32a2124c50708de09221bbce8d00450d5606e831f80460aee2f0864e84f3008c12ec5e10c4203743274231981608be0508c9081fb36946b78bf718c500fe2c0824c804703f423780230462201401f413b8026324201fc0fd004611bc11880130cc60aea011c0fd05d2008c872803f0276433c24484f30ea21d543f987490fd64aa4464936b255e202413083790b621a943d0413b807e03f401184891702318201fc023007e433c011848914a900fe011846f012200fc8678881091213cc030847508961d443aa87490fd623249b592af101209e411781270a42173441b813a807f097407e802321ca21d4402803e84bb008c8678023091203f403190e517021d443aa8fc90fd620349578739029214d43ff811d063e036c32487f31cd213cc884859d08ea016412e431f900a310a098c48d14a9008e098835501fa008c1bb831e86ab03f4011813108420c7e279831f091a465218fcc5905d218c403390e321061d7c6b3877d17ee366c0c692e121c104c6011831f06aa11bc04880fd05d21c740988f0522924d0461390c3186d0d5618f80fd00460d521bbc03100c220ba1aac2e90e3a0d52098c48d02610d561aa837718c204c6018813086ef1234630435580fe0284236431f8046382a172c209026e482a165c2031c6d008e01d80ad0ea239ac011846f0122438c165933f007602b47e4880d004611bc04880fd063e0b948cb431f8142166a165c02301fa0b2c01d80ad1f9220342378091232e12342558545007602b495685c122923c147e4880d08de02449608649007602b43aa876d08de024461a83970ae631cc09b8271001a080a165c02308de0244165803b220202b2165c03b015a3f24406802308de024407e919705d2123428d8487007602b47e4880d0eb21cd400992c10b5a1924184821f23d20e34165839718d90b2e1d5819b05963f4c4e78c3d15d630b40848a3c8613028469d42f386460674001402381fa201401180fd00264e1c32482bb888a4e0c3939077082e0b2c184425d8f122dfa098c06109e64ab42a284ab0bc6174c0798fd91ebe06244084023826203f4285864910ea0ba42228a9f2706493c393897b067a265c20991211d3225941bb802312dd04c607e887505d211143318a9f2706493c39389810df20cf44cd841312ce0ddc38a897107ea008a07ec0fd02620aec2378231002632e412e8043157e2ed424482f30c9219a40c481b9034e06fc64a8ca11c320c8c06d864f08a6170429a87ed08bd0bce0098cb904ba122427985c50bb6170429a835484bb12240098507199a03e43d9825d19110aee17982bb01fa04c428380f90a4a346215dc2bb05e70ef407e42bb81fa1224419813108b2141c2928182826304c415d801319890aee07e81310736192417982bb08de08c424484bb01ba004c56a8c0b0cd20c7c1fb88d7031206e40d387470e723274654877d01b6167488442bb891212ec009850718120aec46b849c85e703f40218489097611bc0988231078a122425d80dd00262b5433481b9037e32741798cd4878b11bc11880fd0912004c28382bb078a2a1c22e439b81fa122425d81310736107c0098c0a883f03f42378131046213cc2448043150e43e21aac6550cd50aee07c8c8e826303f4292813109e603f4244803d022e141c1b880f91a4104c615d84f301fa122401e8117238e1d5439685250e9219245538130857703f4244846f219e3f2440682bb232e0242098c50701f21b3207ec0fd0262004c667413181fa04c4009846f1e0a31ac24680610c564cfc6bb8e2d21260d540484337a21a428a186c11d192d04c671080fd866e2f541868439083e31ec5e991c70eaa1db43ac879b007611bc25b80fd0c92192c72084eb09e2193c22987071b0a170484c85350a7e1ca40c4870107be04c471840fd866e0c3421c841f08de03f20fbc32311dd03f663d84b7238e3f2440687550eda1d4473487590f8200ec960809102b615cc2b88bb30a6a14fc2af8d85025e04cc8f98dbb023a036c88490c3020603f469d832303ee3e9c11f4337861a10e48e387591e5e107c7828337267e321219bcaab15520cda21cce0b08720c32236cf05182510e621c933f1c2d10e61ea84219e0a3182186c30d0026336a186c30d0026199c30d8f0518150c360098cbd08de08c478285d926820c321fbc4f3063e41848f343e397ee149a1aacbb5095613942a28467005e4ab42e985e30b824cfc0798fd91ebe062405587591e5e0d521f0c5ad01210f6601c85ad09910f56279848d0062045a1e4c4390d250d9e1638d4286ab151427280f31fb23d7c2c581bf0dd60b3451c862e861b004c5ff8c9f091a1f2206bc38d01ae4c2a137cfad08ad088e166894883ab21fc8e3417b859a350a064c4f3054d004e27680c90d8e02a42378013015211bc0de8230802708c406484ed24ea0754750850708de47ac0808013091a3b14244817b187a0d9c61641d5819201440ea82b1237e3bbc00941d588de09ba064c0c9044612240ea8e20844703242448487015211bc0ea82231fca08c41e4830d019211bc05482231fca08c48c4809103aa12241ea81b110ee1d7c3be87ad1b760d5471843d5a1963902186c0c908de02a41118fe5046207542448487061a0f269a98d3a861b192c033846f04463f9404880c1019202a4118918903aa122427986ef018a) (ReplayFast.packedGroup 6 0x2f2262c49f24ed08fe3dd8be88437028c275821b0e1e071c16084d10fc20ee431f416d832a0e4478180b1059e1d643a8823f0e6a39a40e5816c897712845cf440b8026386a1e0c7d3078108762058e7a81030c8c2bc87190722064c7cc878301021dfa092c323033a471c3aa876d0ea239a473587590f36010c06d80fb0206049422d823504e208743bb4485837e121212bc2571e910fbe70883091ad90ece4e88a41076629221b4c49f07de0da223ac0ff1c390d161a284bb0e2e11d225dc98105d6256224ec4eb09ae16042bf92c30c7912364b8899d076a259a1fac3f51d56029c12644898986285222ac48f08a9050e34e814288db006423641498b020522201c6550805041e1ac8106890b127c2e4447b8d7a19da195c4ff0fc5050e0a1832a86df186437f414786de051a083c363020d0de61bc932288eb0bb44a94473812237ba047c08f224511c635f86e10d2614bc295856e88db14c41a3c3470abd11861da896c887301c42508ec8886b061c40e8d128857061c68781cf19fd108603883ef09420da6877914f06d10fde4a6893d076a24fa1f7c6c30ce90ea603b83f702a5043e45f810f07620eec4af437f86fe0ea41bf834f080e3b2c1f9437f87e20fbc1bf8eca883f33c45988d00882f064c48043ffa32e48d440f43f78ac212121fac6e707450f862d28db481031e6c3b6808087b7087c169907087ab170479343c5927a24fc1d68940877b4a4c2aa439d900a024207bcb8301ee08d21ccc3db019d0d5640b878d0f161df47358f008693063c2d68f310f162e52196c4f703a216b42d4430980e22dca17dd12509090b56191819913b10ab673582d3244d0a6e01d8463047214d47dc406d80da1eaa141c2c30c7d09f638783fe84f7069c82442798536040a137c5c108c1098640f8d5083cf365c62882631ac101f603e81e684ab15e43de421b858222a20c3c1d10a590516275863d055a162a09dd0c5160904c67828e1c824f3bfc40f411b8a6e14e441240e39f5a41a2064d0e704de061a043c27b10cd015e05380e10059008e27789ee802f06e40aa805709ca153c07180170e66400400e85ec8027008c746813b0026032408d83d5006201842468023045613cc22587510eaa3f243f98749101a479c9548781010e14341bc826104fa1e7c41c85f30c2e41ca08dc0130192046c7a48013006201842468023045613cc22587510eaa3f2473587f305aa1d244068e7508e61e0428782ed1001046e08d8013019200c4030848d004608ac279846f02761d443aa8fc90fe61d2440691e725521e04043850d04c20de4093821b1a722f3c12a82e9026209f404887a70f9e3b1c6dc8b5b0289095617d8d38843704ec064848d09e61d443f980131f9220342878649255201843aa87490f0209cc2f8821a834b187c775413b81923d24009411b80262684064c0c918f6004c292801309120324279813b0236047c642411b807a141c0d2811a8437419c01141a5822e1ae208dc0f9183d032606480d3896e2eca064c0230192034c1488e8481a7032423783550026046c18f80d28237034c08d801304f203248728d7922023d3a08dc023073203242378355002609e406490e50692046a069c0230732034a08dc1a5004603241578013052202bc08d8750834b008c06482af052209e4024801301a6179412a821b14ee02ba069c01304f2032487283088193008c0b780c880df0a640ad806f08ae0692064c0c90732008a064c013004611bc069839d01922ed46b78ba90505032619682790192004a1cec32d0a4a004a196c32d00460e6e14c90a4865b034c196801308de02441a4c1971b090cb606982790c42004c01184f30a0e11bc244803d01f2045c5da8ceb15ea0a0e08e819d032e0a0c70c40d384f2008c00984f308de0a6419680c100ce1ed41a4848701a635bc01c907903960e6c0ad845723e6267a1bbc15b06ee01ba1cdc1d10121034e069832c86ef06fc21582148693004c3da84f306e235bc01c847b01550cb601182790026141c237832d090e12241bb83491ade462c01c809101560e2e7e4880d21b64b021bbc02308de027413c84f3002602bc7e4880d240e11bc1f0432d84f2004c279850706e20cb46b790db25290cb6009802305320cb21b8c64b0d050d567fb809085070a0c048432d8fba2ccc868431f80ce420a13ccf0504f10c2e4ad80d084f309e41aa8e4085070e74037c299009212dc0ad905b241601bc21a832d071509e6011829904f219242448f65002509e658e8012827712241b8801281a74204009c0231d1a004c66d80d3210e04ea0a4c6f90b1504ee1bb813b002609e466d862101a6008c11580130a0e122407c82310b5a05248cb42798026034c0f98ce501260c7a124c4eb14950526406880b101e1fa43f98749098903b62bb84c6813b012414c815b096e0274036c06d01cb12dc0ad80ed14e1034e011814905260ba413c801319ca2b4c567846f012208ac7468ff719b60924605803701a632440728649153e1bac30c874b0b82169c2f885950ff21d3c3b3936b242a0a0c73a40d380263fdc60580230526034c40588350c9211143938a9f22420c2a0a4c27908de02440098ce50ace333c01184f30a0e3a3466d848901f20524648880b00ce1fcc23a85530736299c34b8c0a873714d42a492211939034e56a87cf01a6)) (q (ReplayFast.packedGroup 6 0xe9660d8f091a3907c610980c70c960d1c1d281bd03e213b41ba43cb802631fa0f8c213018e192c1a381f1074b03e40b9855483e311b40638213068e03e40de84ed0c964e0c1ac83a5029a127c1a682ff07023e7496381f1058a3aac52889f70766123c0e98c3a8703127c30886a90d6a17d457b42ffa7060d640de84ed17a20e0438186f9067a0b1417f83b314b90e960de80130c960e945348487091e193419e8c5b18de30bc4ed8c3e874b06f400984ed0c96469c29a838118b60fb495943818b9616a21acd1fd0dd90d1e1a380c70426192c07c85611fca345a1a3c0f9018e192c15182128603061c06142a39fca4b242aa421381f2031c10982a306020d1a1aac05b1ca10d1e32589950b5a02442a88bfc8603192c27a803d099202d42d6833118210a8e06380f90426192c15183010ac2321a180c0930c9613d401e84c9129216b404880710a12149a151c0c704260a8c32589950b5a32da151c0930c9613d401e815d022e25242d6848701222bfc293426180920c52109d38303ce031a0f7c1b90a92055475b856d042610cc3ba41e78c963d8a0d5c03d066105ce07c80bc828706ac25440c7818e392209dc0191c6a0b340ce928d136a4b1c21c8026818f031c2cd40bda27a013c05e40c786b203e409d80c702864624750804f1c6a44f40f4843503ce0e940f790fb11d61d7c09f877d04c1050e1ac813b01f2050c21a84fd07e215e42a1414386b204ec07c83550b06031c1519161060206cc0d5938b03a2050c0b988e9032e338a0d5c99317c606aa180c0f906aa38d47dd8f8085470d540e8822b095224540b988eb124e07bc1d581b3050e3b645e08301123107be71a8fbf083a24720b9c1d1028604fc64141439862095c64c40c781f207bc05e81e9086a24946fb8ea109da13f448a80c7038e1c2c05c88f7125200bc31381431ad2062c6ce414389fa0d1a063ce35083a24742ab8fbf122623ac1768917018e10243af89270d5a1df448c851f04ee050a05ec4ed227a06c400c80bd231e3ac48b0817306c60a8c16283cb263e0d120f7c0f9089207bc0f48435122a2494166870b125218941c083f11ede412c02d8c0687e3329c12b8c408703314412b8cb283df03e41aa81d107e210548b0817306c604b415182c70cda06cc98f918e82e707bc1c08f9d02e51056163891487e338d4166841d12823eec48a435589fa0a9c659413b86b211b409d434785a62e9477c4327896e0a642ea8612827704ec2cd418f89fa15e40c78354862b0a642114173882a0d1209dc1730276462471a84b705323e6c35a85d50fa213ca17fc9b9062904ee0b9853702e603e406984b70532220c32682ff096e0a64441814f0d6a0124385840d21122b2409d8bd685ff2624024911f1ea105ce07c80d3096e0c9c0b9833f084238d405f81b1021207a421a8e152456246205fc33f084202fa0b9c045014612dc069864d208e0cec0c481b105fe167c2e58e0d1ad205cc6ce42ff9f4a17bc342868f0b720d1c04a814f05fd0cee2769274864f12dc06985af08de0cec193870b0a4a1c7c206882913490c9e03f82cd064e252c4a1893d243e24dc249433b81a616f4385858f0e521c7c2068547086e104c38a833b07e21a2c29345bd859a23ec5728ce28b5f12dc32690470b7a172c2d7853501e615cc2b4814f10b21a3434885ef1f5a251c920840c8b7b373c66081d71c1916be2e5915309b21f9c65990ff19b916a627685831cfe164429a86eb0b4f21248a9459f836207a421a8922817f011427680be86b30d642cdc0f91a8913ce1fc8dc4874b0fe462043598b3606f427684f3270638d41ac8c83074a127c5fa8bf10b3b0f942ea8608874b00dc722848b10ee0b4c1d2875f222e37121acd3832362166a1a6c34d06b21a0415190468b37109467143dd87ba210c005937289e70e6c7f28ce3007a02b43aa87eb09e638522cac53504b115f624f92f5130d15de1c48d3a8aa3123c8dc4543a06e0b4c3af80c6881b1ca4206871e868f15c42b981a90a520d1a291c01319ad125e63b8d3721f637a2236cf05092e150c23691270026337c63e8e8d1c1e151495684ab0ae617042de44978a862f7420cc4970a4505262a284e50292154210ac72720ee106410a4543a24e150a2b1c27705f115560c381e91249150e23685430c9615542b1456f806213222b1c0910ac316b44ca4555892a024c291c4e50a45154607986008a8711b4746864b2706088a29cce8d092a4e0c0bd43478b720d1a128c50324ee054c2b185b504a206a2199c3330db909e619180db04f208d2236d12708d9146e0d3923c88db11b40c88e8d08da4ab42f181f327060b3419e8945129624f42d7882d243d11b678284ab229215142b48573025605841a7838720ed038e28d85f701c5109627e82a686fb1b2490f842506fa000a013c02708d914de2518afe8a6315442a184008a5b1e7429a91ba829b127c0a6855d0ae114ae02482990871134e2e58e7c8843097c267842088e3134c1014389808a0e22128c2510e3e1b7c238824c8a4f0b3421086070a4b1c2c1ef87288843127c257877325aa15642fb85f50df61ca421684370841148e95685452252174c2f1814901e614cc3494521892e2e7a28dc55902a617d43dd86fb153913ce543915289e30b1c4a444d1806a0202266c037091e3fd2263c1b109d6) (q (ReplayFast.packedGroup 6 0x2446938f050b5a004c70d8f6f021b369c0fd81b31ae2065c48440ff8026332200ec02b000a332c06f8dd901fe319c385810d1c3a139400e8d731e6a1d44734911b134636a200ec4e5111a2ec403e901b0a9e07142c9828b003a15fc7fd410d9bb203e4694805b20bd03fe66581311bb203e46948f6f1b5206cc38581fb050e35cc29a819708c6242c313890e81bf4e0c01540578986133c411402b800a00ac02b80df1c41039624a8fdd02f5037e74684ab02f502d6360848280af387402b8dd91e0a02d46338ccb1c32139403080df1b52151447a8d73212604fc2438fdd059a07dc6ff40df89f2112c96f8e1880af015c05ace23010301f420c40579996386422584f926824b7c6d4402b800a03e40158057002602046568c89199216b40e88b65180201c425185671682088a040d0cf1f92203404080af1a160e5460a40afa19e1d447358c6b21f63772040c013015e128c0388080815f375c693905f096e0164040c2651a85015e07c84591c32332c6948dd903a204840cd81d720be095c6d48e230016016463384a316820b346ff88fb06b609c40d68d72805700140158ccf002613d407c84491c3201f486787510eaa39ac3f58057015e06240d3808101be305467d80b51f86476206fc1211872123c959910f01be127c41989e3131902be86787550fd61d247e4803d002603e40578c6b091e476495985c10b2902f62479346815f319407f93471a4d015e00984591c32015c09780819a4e04846d3405788b2069c2c181d9025e0392015c0051c55001e08690ce800b11b40158e41005611b400380570276001432584f51bda16b4960880d04be15d44729032800b015c002846d005604ec00380af063a02f43258561002607c432584f5189a377c6cb85790102062445892ba8103192c2768081069a0242040cd971bbe0b146e5903d11ba274401a80810f8d02f609d8057000e0014015846d0362192c27680bd0b5a0dd41628a58817b02bc00981f10122160c27680a30a0609343e88e7f0b760ea2057cea1015e37a424b8d810ebe02f43be82dc815f192c05e816c80af001c016c1bd09da0dd492c93830589001e015846d0276192c10b80070ac232c2003c46d0056001409d8217000e192c45784f5129202bc28180771cf6015c1cc8129026604b493b848706e2045c0c4866f005e00c401d802d0226090462c405788da00ac002813b042e001c05780770c96252427a82c7173e2d542438225022e00bc018803900ae30b2057c01309ea024463a85ad0add001e32580070c96079c27a8949058e050c2d682a71a1d001e6588c0306aa322a002c13b000a3f940b99189005611b4009800725921144281809107c238ba003c13b000a3f94325802b08da084c17186ef14c100160b9813b09ea00ac2368013031e085c10992071016200c0a18005000e335c651817d1961001e27a9207101a3f240578bd90cdd00161098cdb02c613d4903880d0f5a3c447e483ab0c9613240028007108a3014076836f23d21a7c37982d110e644ea0f8c7bb178d050e325816d028607c410a41438366160c0a14217a706063a10ad0391915084e2d68dec83e313d4903880b1cd620347e484c922d600046ae90d519dd063e0f3813a82e74bf40b9417d8a063c1c2a9877282e704ec32584f082db07a42158924818f031c7f28cd9037e10f458582171b02072c0ed88711b6d031e7f28cd91c0e00ec71a80c702da36da063ce071fca336405281a71036076c0638a4e827711b40158e3e82434a243a88f60818f04ec6c0402b82e600ac05fc0f91a8d00ae05f802b018e05cc642848f00b62d246fc402b805606f427680a3018e05cc05f801317ba13d40c78e47024200dc24783ed2566117c29a85c11cfe476c8008fdb0b1e15fc134817d0e0609cc4b98400831f031c0b980bf005613d46428037091e0fb495985351cfe49840bed25303a6371a090c1bd09da2a941a6402b818e05cc05f80130056063c2be849f0a163214672805b0e62170419b402b89ea00ac63e8bdb17be337c02d877902fa048486181cb026e29346df418f831e4e0c71b418f89ea004c0c7849f13160a5c2478c33181249740ce875112163cc49c4418f98fa02d466f40bf82e611b405f84da825f01c40ad905b03e102fe0b980c701f202fc1cd812f231238dc14c8327096e1ad43e88214825f02fc14c80c702e60e6c02480131d6a024466f804905323ad406985090632362205fc46d018e05cc5ee812f01f2063c10980bf084206c471b8215830e0a8c1b583491b8d084e5ee84a30a4e350a0c7c46d018e05cc5ee812f002602442d68213067607440e381b11c6e063c6df4213802602442d68e0f008613d466f8f1d090e0d9a097c1f11fca004c66f803d015a1d440ad938301ca487471b8133025e4a248f98dbe83e3128c0ad8a71029a0adc2a39047051a3eb4221840d0b1208520b9c0c701f2192c109834703e20bfc1ac81731d42004c0f489250702123c4c5849f083e02421c0cc11039e303a1acc64b09ea11241ac8037091e143c87c8ca510190d6627681bd002603e453e8a7f18360d3624f859c85ff07c41a380c70c9603e417f8013074a127c4ca898b0b5a123c60842ff842611b407c80c7068e07c400983a5037a192c276938306b2127c17f82c5069a29441c0848f1f3a4b1c60b8eab0765) (ReplayFast.packedGroup 6 0x4dc493b4129802638f4090c4450cc601dc3c4907680f7005c66d807b1a7637b427b805b03a204a2061c649072d01ee00b8cdb100a34ec27b80311c8204bc705829300f638c415786190e7e392a03dcbd5002638f402d84f702423d246dd87590ea201ec0d387351cd63614061819d039618645e0838d082647a4008873d0b32168c4f3412f9c8234ec02d84f7025e3d243ac875101ca1cd473581a70186072c0ac8bc0825f016c1158bed039604a684680c2802f141c03e80170102044c09491490956151433181490ad215cc2ad816106a20a744e64129a67e004c9a08e471b8215e47469341002637042a284e51c2221d48e38d8b0eb2214c39a81cb166e12ac3eb80cc824b004c66f40178102044c0098d4100b6004c00b809121062d242438f371b15005e009850700fa4d046e08ff11cce1d7c6c58fc9002e471c70840818a0e0202084c2631951040e2a29129092a1d042998102816b1b0c05a41038bae179c2a284e701e61bf489640ff8a9e23d206cc19921e902762838649003900b628386490059025e1d186e507e901be262850300ee15741cc406d80d6171c199809680af3c14003c06d0caa001c476809d1c41001e0368655013a001c70e815b00de004c70d8071213e416c02b406f896e056c04e80071c3a349403f8e190026386c038909f20b6331c1668dfb0ae604846d280fd01a6151c0d383a0800f3f94098810301b202740098007199214ac02b40078206036400984b702b60adc036809d02d600f4003905b17b20ddc295806f00b235c40e5811d025204ba003c1bf00da192402b8dfd000e389202bc2c700ad0366036865501b2040c04e806d02b62a8466681091972012407f4109991213dc324922481b30274667809d090e042416480d882130b3486787550fd6121c0ad8e1903e601fc2b980d30a6a151c19e81091a5638046ba8323024a06744e381a71b5504268a98e028207027471540c7a1ee34b204ec0c700920a6421c809d018d036614c815b048617047e384d8818f03640638fe519b5031e063806d02d604240368655018e03647f282c700ae040a06cc0c70976036409c8fe5198904e67f284bb192201b432a806d0c923f947c18ce481b301b432a8139018e3f94163805701b2348c01e83311c2d015e25181bf00ae48fc21e870b0ee64b54294924d07e617d43598ec30e45031e7f2813b029a04ec0b9806d0caa04ec063816d02e7004c71e416d9a6e38e40ea8e06827701b4106813b1fca01b4324816d0caa004c6468cbf1f06337a0b6c13b1fca338a09dc139026204ea09cc06d0caa04e20a6c52319b1031e47680c682870c8c0ce80fa820729c40698547067a38c470580e50a36361206cc03d015a1d543f5876d03e601fc53880d30a8e14d419e84d922a6173471b814319ee0c8c0ce82f31486040c06c860e828702b43a88d91033a3cc494681a71b8d04ee009803d015a38443aa87eb14e214d48a98e46827329c429a84d91c2a172c72441358b82118a098c65500d903fe18a80fe825f23b4024815b062a04b60098d26800f172c003412989ee41e204cc045067e3eb475a406d8132427c03680988227004c670410d97a2047204cc01d20220262084c7bb0439026604c84a1003a05340ad82b70e0e1c7c20687150d163eb404f40e59a7636148618dba81330074310809901ba056c25b85710ae6100c04e82b70a5213ac19c4099803a056c27587071d5e07945e880e51c6a12dc04e85710ae6103438f82830a5214d438a85c10ba2157c345895707ca04d416c8189013209cc017810908c636dc6c082791c0d04266538c9904f23302072c4eb104610f40df858121361c92057c40d14c90076002801d1c5900b6002801d1c5233340168ddb002638940578c69001e36ac06f8545050e039206fce290b5a060c0868e1e815f38a46ed85ad00fa004c71280710a12149c4a2402d803a001471480131c4a14e47148ccd09ea01f40c18e1f018200b463480af1b5607bc7338d74815f333401e81a7211602f2016c013025e389200ec01d224e00147108005003a00b471580df1bba16b4084849f015e261a084c0f9000a007401680df1c56377403e85a1061216b427a846f03a2108470c92c903d227ec6bb8dad0332036c906909d064a067c09c8141080a12d206fc11301be044c04885ad09ea004c5d58e1b1a4e07445b28c65025a042409483270af21f446d3412d838e0cea094ce1b08922eac70c8109064e1f4473b8da6821338640698d71096e37f419d810925ed044e6ec8e1d01f234a40e88e2322a21d843a4811318ce11d47508bf31ae5044e70e80f91a52388c6ec81d122a21d7c03384f908922ec402286192066412c2ba8da904be1f448df83270589037e07c840a805b00b400e40af891e31aa015c0131c4d0076002801d01be00ac05740e385de3222057c5670ac232b2015c0df003a00ac00280e3015d04360e88b64815f043438581fb015e13942a284952252162c00a8533099e120423f855d24121ca421b8160815f37742d6899504ce38840578d2c821b004c0488c650b5a003c08640e3800a00ac00e80df00fa044c07c8129025a012c25092770aba054c3dd806b01c504b607c84f51baa16b41338511101a3f240fd8f351add04a60098f051c35044e08984a100e201f46ee85ad128a2d0429341138026))))) (q (q (q (ReplayFast.packedGroup 6 0x13d424786490a1e203c3a4807b016e13342e5803721f21a9429a849f0ae6263409b92470116017c8eb40b781be376a03dc05d0a0e003c01480f9006e123c03e807b037a13d400e864921f2143c26685351016170491f8e7f23b63f6c2c78e6b0e06038c7ec802b0bea031c2df801b016d038e57a8ff11695031e13482c480f70174283800f00520074324850701f200dc24780c7199d00a6014807b00ba13d4009800f091e038c32a810d1a4e0bbc048410d80ba01ec283800f05be38647518ea10e0e123c03e810d0c16151c29f833d1d5e127c779871f131e258c3718460821b141c383807d0213182c8ba8eaf2229038e3838507006e123c03e81bd0b1e14d487c86490de100a6007807b00521954283807d01c6024422a80ed8b82182a071c7070146141c03e87bb0a0602cc2a3853f153a1c7c1b086870e2902ce3838fdf03621eec05184eb0b16281c24e80b2819f028c31f82bf016702cc09940298e0e01ec27a800f006e123c0de8f4d197600542c784cf0b02033c29a91c1005243e203dc05d001e123c084807b01da038c65640ed806e123c0768649018d01ee83d84f509d61c1c5e8810d192a322403d8ca0821b04840c4811a8213017427a8013001e0424664810d012216b4537410d802613d409d810d1ae104ee27a81b9024300dc247870701da163c324910a8213029402e850709ea003c01b848f00fa1eec281807702120a54383813b0a6a14fc2a3812121f104ee38391d500ee140c275830322720e62084c05d09ea003c66781091aee04362758707021a046a090c3610c921a1c532411b891e03b494791e28213141c27a800f006e123c03e81b90a061eec05284eb0e0e32ec74084d7075214d429890f90b6a1924842407b806e123c7f880db03a61d7c1f48b7b0eb90176283807d00f613b402e80ef857201be32e8707071e190c5038eaf0b1616dc0d2405d8a0e01f4007805d00f601bc75091eb09da1b1c24780ef0122004c7fe81591b1203d69aa8dbe81df017403d8f4b088a00543c4930080f70174007850700fa01ec07780c3002619740768ac708aa170476740ef81860e72076c48f154d030e32c87bb09d6029424f813b1d9d02f60cd8d7a80f70174007848f00f6004c06180bd26ae337a061c00f00ba01ec22a848f006e465c40687e908ba14d440787490b82198c12c407b80f6030c0098e46818701ec05ed1b7022501ee03d81211bf101ee8db8121196d0176007850700fa042403d805d017a0ae43328454817b464415c84ed15d21964229853f1fe5017603d8109001e123c02e82b5056205b202ec00f021201ec05e84ed006e123c224903d0186013c8c483c3237e0624077813f09ea11548cb85ad1662203440788151a0a2b8456e87e901da1d243c885c308ba467c04582090402046c02f805d06e60fec1a540ef891e33b41ff8ce6818740f405e801309da00dc24780c3027e11548cb8b31101a203c04687e90e9211748cf808b0a6a1a94004805f04e603bc09e81c7003203d469f8d211a0a160c9b28185093e0f4450240f58b960a1c67c40ef81de172c16540ef9c0a33e468e91d7033206c424f89dc818733d40a68ce8817b02f415a82b1091e05b205ed2591a2d01ee084800f091e016c03d8b490572131c8c882b903d20244247849f030e27d203dc05b001e123c5a48109001e030c15880bd1bf203bc6b284ed006e123c03d8dd30b0606c42e58eb281df02440828549030e3ddc3ae40bd85620ad402d84f709da00dc2478449037a3a9c0a48101017a117429a858f0b1a1bac2ba80f514a638dc07782631b3d03be71b832306f603bc3a140f5837a13b42478ea702020ac415a817b16fa1d72061c10909da40f492c8d650186013c1e191bf079d030e0078109207a49646b2805b09ee123c22480f502fa374413a80c30a1d05f60e39259091e3a4c6e940f58212496481e800f02fa03d46cb807b01b636541f540f589da160c0d8885d237d01ee27b8037091e365c0c3875d202e1d7c3f4845d0f6603d403d417d891e358c6ad817f1aad05ee397845903a6083a0b6c6b11a8d02f601b84f701790426007848f00c63244007810900b6123c5a48cb68213004c670849f088a29b4331872727060a5c37c841319aa32748e083cd0211056e14a8e7b03d60d4c1b4415980260244708814d8b961152099c0770a0639ec1cc813305f60f4a0a4c4f7006e1fa405e4139843e41b48674081877e08e2007c00f1c42003c00980811c4d003e09c800f18f504ee22985dd04a104e60078081079504a60098c7c81b316b41a0400f801e04a406c800f0a0e01f4037d1eb0a062e6c037850323aa0b6c03b82950f7616ac0de843f231a086206cc00f01b204a6893817281b3003c283807d157a04a409c8bd51a7639046c2805b232237b409f8659043616b406c8e3082532af469d84ed09ee04a46f68bd503a2405c3af813b0b0606c43e8825f0786041433e8e311c1636142d6833d05a904ee6f68dbb03d216b42bc88d5206504a602d84f709da47ac0de81011d4e1b1c0944139809a070c2278e40825338c46c28e0b1b76032c0c9888880f70f9c6ab4017839a3d9a007c50700fa005c03d80131c7a336c094800f1bd904c693b80d58ab20ee4327400f8a0601dc00981f10062291424f85f724ee003c2ae8dbb01aa0d3c8af8d6a825f) (ReplayFast.packedGroup 6 0x6e00d805f005204a202fc0190026006c0148e3b224e017c01480190026006c7468e3a80bf00a400c800f0026006c66f8e0f04ee38ec1ea92ac80530064009801b267e38f200dc019003600a463c8abd003200a400d8c79181246a400c800f00be00a400d8c1f18f2317c8e387511f9239a4406802b2582314c8039341186642d4621402981ba006c081802880bf006c02f8029803231ea00dc029157a006c04580290032003c8d482e9058e3dd46a3401b8052125427380dd0e12177c23280150036152c2a080b51e420f22045c02900bf006400782e90a4100a600c8e4100523a8c02ec019001e007c17486ef1a76336c02d908d248900a600c800f003e00a402e8e091a720b4c13b805b00560e0a02ec0191c1600640078277006a0ba437784ef1a7613dc02d9245043e1e94977875f0c921e543d68237046640fc15285c10c2a0eb432082c11c6100a67058d3b19b60f6c8e3401f8032003c17491308033017400c864b00be13dc014801f18aa393c960401f811600a402e80190c96017c00f91891f06318200fc0190116025c24384ed0052017c02e801318fe2aac3258c731f060fe46308c4504f61f4400f82690b760ff204bc05f14d2017200cc01900523212045c05f005200646428c0b0356017202fc0190052141c02e82e901f23082014c02900be016c27b8019091e00ac91b405f8032141c01482e901f2004c01b848f0116017c04b8091074a3dc408b8c8d1d42013c89e841e812f141c07c848f093e4e0468b408b891e00dc01480190a0e0ba407c805f0c96112427a811721f214b4648405f8032141c01482e9017d00ae17485070c92001200cc02b0796017c16f802b00be00641508c44803300ac639808b00320fe461040198056017c04b8503155613bc051862101ba030c622810b035e00642c18249231e09341cf85fc818700ac02f809711be31545df8c350c420374067864920d5025e281802b1556017c27780a30c42037404b802b18e6022c281805f188a030c6398c45072206f417a8f5d186a3c5c20b40c38b4a315204bc583098e093431b861d0c3e3bac858405f8056017417480971816315402f8c7309ea16b478f8487173e30847b78c45049206cc2a482e3186a0b4c0cb88fc80bf00ac555809718aa302c02e862101ba433c3ab878f0b5a205c02f8c44812f00ac31080dd155612140158c0b18e6433c3a8809718424a244968c44812f188406e8a45093e025c93b40b38e0e193c32a85dd0ba23abc7ec8144812f15743dd85f70caa4e12015c48f0052004c04b802b0166024406180ef177e46242bd8d8b1c221fc409f8277254903be061802b0052025c05980130a0e38cc0488f7d01de004c01b848f099a143c2e0880d10261f0417c827304ee384402790cb057e094c8df81c3064237046c58391173903be0098be9091e188406e86491a7a17042f081f51c21030e0158097022502ce08981bd00262fa405940b18b4a3702015c0c305be030c0158029006e123c27a80ef1d46046c22f85c10242143c409880b101e1f047358749021a2b9c05841218c420374324860a8237123c3f583ed101e4e3a084c707021103be27a80c3006e123c0de80ef21f214d47ef410d90de348a077c6490c42037437840c38056025c014862101ba2b5464883ed256614d4338402b891e188406e802b018615ec3f5880f019e192495f40cf838e0b04387863f01de12e2061c02b00ee140c3dd809700520ba424780c3196e47548cb880d0fd24acc89c853504920e62061c1bf016718840fe402b818600ac27a84cd0b821954067402b80520ba4061864900ee188406e80cf005602cc077c0770a061eec05283b90a5204ba015c1bd0055033e38384eb210a135c82a81f9019e1642061c25d012e00a4174848f198a09dc2c285c1058610ba058cd331a2e158c6914097891e188406e8653208101760458e5d00b9022e045805d016200a40078c7309da06c41e1845923fa025c6428c6109da172c61a80c302461e6c37587ef23de42c2071d34d0185025e27681b10786160c15c8f39030243748c784110746025c33d868724d6132c2f440c38b96260a045c029079600a4639850700fa003c014805d011602c462a80c31842302c0cd91e30eae3f243c7880d0b5a07449608af10c92106c4908de320ed030e605819b23c63f2440680770a061eec3319197090e49dc0a9855d0bee4692058c50700fa003c014805d011602c46398c4509ea13b42248c550af239dc0778c848163030c014800f18e602c460540df89d601ba061c08b00ba00a4007850700fa0f2c0618c0b18aa31146429279023e13d42d68751090e200c85492768117017404581a7088a198c063cb7f0e4e07742098bc081170174014800f018e06f482e8ea101be30ec11087c318ae30ac2bc84f50115037e02e80c71e9600bc75081bd20ba00a400780df01c630dc61185cb1572048a071c4f5089215e41c892bb2032064c3c98c270b96087c04082aa81bf01748c880291909031e02e8029001e037c60540b181a200f40588751018e311206fc479100a3212068c1951889031e7988c20816f14d437585cb0b4d022e0e98ba680f702742d6815c80bf160c07384eb0e0e3fcc32786550c6a051202ec02918d500ae65d84cf052a034417083650cd100a6283802900ba0074007802b08b2)) (q (ReplayFast.packedGroup 6 0x846fc4003864600f400180fb08b600341384021801e3fdc000800f0a0e015c6ed400585d20012003c0291c820006000805d000e00843258e9c80430174007850711da008403d853701a501ee007850700ba23b4010807b090e024c696800f0a0e017447684f50002001c01e8021053e347c6918cf70b96022c0cb808f2589024e009805d001e141c47680211a8101ee000805d0042047c41980c4800f003c000805d000e141c47680211a2d001e014800f0a0e11e4003405d800200a4007805d00f6024c0b7809d1b09024e03d800100ba192c04e929d0125027627a83d8812701ec00080210052003c28391c723fe0f8c6b3407b8052141c007805d05d2015c6f6405d80420004014800f00fe141c03d805d0942024c050918b04ce49dc27a8dd52582154c2d6880d10163f244018f351e0e03f2049c0291a7501ee01080010052003c283853d00f6028413380572226375203dc029004234ea02ec021002600a400782f11a69008600084f7054e003c010853700020174049803d00f6042a049c507001e017402b8001005237546fd838b238d023e324808d801e0a7c014808c8117003c14f8001023e121c014850b1cc6198c1c986eb01150176007800100ba0a7c08f84870052198c046c3930b2e022e7d280ae80bb003c01080710002004c27b802900fe0a7c251805d0126471c3a88fc91cd620342d6850d092226a40e890d507261ff46c2800b00ca17043d488bd1cbe0504140405d805202fc6f640218002004c014800f0a0e008402b8dd71c3600f403d40218042003c0b480010522017408f8479090e024486787511f9239ac406808b055e074482f92c1244e016432482cf20b61ad494d8429011d022e00984790122433c00787570f1e07442d6905f00b21b3c82d8137040222f405e40218002017401080131c21017600980291c79008686785cb0eb21cd43cd8f2f007a003c03f86190c5a04e416b805c8003022c0008021013a141c0078057011a01148c480b701860c541c481371a2e34cc2d692c1083a169440a8d070f220414104819919ed030e05b808d0002022c0078507018623b4069c0131a8102de0458021011a003c05b83891a5902de0468021011602dc28384f5001e186406988ed0259022e081800100420274046826b2312141c00780571bca0fe4169808b1b2e210c818810d89da3e22081c10d00260004010809d001e023402291891c3216b40e88e512582002c40688150f5a1e4408b8315026e081c0818200822f0084713410d8042042e283800f01df015c6ee40b78a0e003c02b80910712342a000c00100420274007808d0a0e02dc07788ed2582203478884d31a4503be0098029001e15dc71e40d38052003c692838926ee4b2470d8d6f14523692062c029001e141c29e88ed1a3102de283800f00ae02441c48d16812700a4705400189ee0304010809d00020744960880d10163c4473592270126393c2698e02812700a43774001801e141c01080570122128c03880b5011a13b400081c701260312000c00f021611bc0468021013a03bc27b80c10a0e015c03f80b70b5a0744728851100160004406880b102a3c443ca87e91cd6200c3c8922701a604342e58bad047208dc8a984bf05d60cb40a38206821b38145ca8be11b4204146b640d39c0638642e582390c5e0efc1dd8204816f0234276800f0042027407784f70a0e015c6f28dd30b96034c6b2810d0b0606c473f80b70b2104366cb819301b63cc478587930e0a246c3b1800b0601042e283800f0042015c04881d1013a13dc2d68511102a1e4440687951e223944000800b002603bc7088e331c4e172c7c280810c5d03be27b80ef0b5a1444060802903a2202c73586ef244d03be283800f00ae033e0148dec818b078c2fa92d5099e097a010c08d018a1e1c00782b100410316007808d008a04f404680c5001e011418780a1017e024496480131a5e34747e98d00818b003c0468045061e0a7c05f80910b5a12dc6d8809b026e016487a8189067502360078013011a14dc670408d818a0234283800f00ae027465b92c1198a203478884d2811b031406780ef011a08bc007408d9cba074400780490b5a0a7c25b8113062a347c66a8c9d026e01040cc8393040243d42e0878d0016002430c8f11011a1eb48f480fb076a18b2081c3af23d103be72e800f00fe08c4007829f0052031417480cf096e3b340b48cc50b9603bc324867307260b647d285f70bea165c2069123035103be662800f1ca24b040058059101a26a43ca8cd512363272067c0bf196d03160148cda8187192c283800f05d2015c04892c1102a1e442d68013005246247178817259236d205fcff7001d025e02c8b06811739ac74a91672489017e00780290a0e3fdc003405d843e3c9c8f4823906da1e8c47840299e0a003a00fc41b08621104172401990160744156400f8032003c63d800f1552004c20c8c7e80370b4c1ee8e7c801f003c02e8113001e00a402e8ad10831003e02f9127003e022c02d801f09ea449c00c800f0036192c17486ef018a1d7c3b28f110f82462417b8e311d160ec4602405f803e449c04b805b00bd025e00f91270117006469d401fa24e0064009801f1c79017e00c800f0036192c69d8e0b09ee2e2202ec0a9006202b401487591e5e006c00c824f001d00a600c805d02e5) (ReplayFast.packedGroup 6 0x3f243f48b0123c502c605889c9028602c40bd812518e606740b3816f210231aa0b3c65f02cd04960928c7a82f7100c0a140b182f6050c092933f016105ee7fb80568287050c092808f02db3c1404841439fd605b409289c918f6129401c8c6b015a1d6439a8fdd028631820b6c9c9190905067fb814c824b05b40928ff713920502092c16d0182023c0928c6a82db0ba40b489c902da05ce862816f94b631fa0b6c2e902d227242128c8482d3015c04741658142023a0aec2c1004505660e580d7843e406439580d723d1052e7c9814b089905364e480568293122c0bf4147837a42e2078c21f0b96010422487950fd21d0c11c80f122a5051673691648287087c8a1412f8c320b4c097414180ae00b209dc3910af213f406d81931e164aec3c18011148d04e610f9173269a450a053c0a70b060932099c2b90da504c695082a6825f13f42bc826d209504b607e801701f63f4c03d4129a102028a002c649000904960318487266501b61ef806c824326640904107977e47f207fc4e501fd009e1a88106804b009401341238caa1bc2090c4ed0655046e78180fa822f072c254818680071dc48638002807700ec0a14113936626bc1d889ac82170eac0f981cd122e161c4a9410984ee42b2000c0011f51041600083068207000454d40fd8002392207dc0011c6903d60008ac881db000467140e5800237da06ec001165103660008bf081ab000465940d38002329a067c00117e903260008b78818b000432840c3800237d205fc0011b1902f60008492816f000470e40b5800238aa058c00118ed028e0008e38813b00046c0409b8002363a04cc0011931025e0008d60812700046b94091800238fa047c001190502360008db6811700046a8407b80023712038c0011b3901be0008dbc80bf0004722405d8002361a024c00119b900b60008c66805700046ff402980023172010c0011b9d007e0008d6880330004660401780023852009c00119b1003e0008aca801700046a24007983a000600380010016004c01540018002004c003823f014a188406e8029001e006471e40078016001c014802d1a75002e00780010c42037400b80a5002608fc25b800b0a0604c2005c0170002007c0058013001e33840229229259202c471940178a0e003c00f82e900ae001c6488013002e350200fc021003e004c024802b847e00aa024c01f0042001c016cb0f0055007e00784b700420004283801f005a0284667804524524ddc9648af91f1638646bb8dad1c0609cc40f80410646087c311402d800e00040078c9123f634b2010c0070052003c69d80a11c41007e0038001001e002c08591fb1921006628180d50ee5002e283800f0142015c0488389196d001e007800705320c5c000400780320124060800703e6004c00f8021005a1924000862101ba01748e387511cd6074482f922700160bb40768e5e80bb2e8c01540498182001c0f980130032007c010802d176e00aa016c6490002188406e8029001e38f45ea84a1061213ac383864f01ca1ca438f840d222a268c7dd84131ed20322010c00109d6030400380130032007c010800f00e2128405a864903e6188406e87070212193c2d681d10a7e426439489211fe6458454b40218a0e0004324862101ba33845f4850501460424024864e803f00b4010801e805b006432480130002188406e80291c7a13ac016401f801e00048fd80190c92007c089402d8e0e00b4037401f8e0e00b400f40498a7e0ee2016c00f09423abc000862101ba0a7c16c8729081a17dc89185ce8033001c27b8019005a00f406c8013001e0ca41f7402d800e006401480d91c1500660168019000d00b60168007002607cc7138ccf002f000432a8016805b001c2d680010cb2265200fc0010c42037406f4007801e017c0488071000e007c25180b50057000431080dd08750086000862101ba003c32c829f1f3613ac03786350165007e02f80ce802f003c00091fb008a01c425180b524521c1c394840d036e0262003c05f000e005c0078045000248a46ee81651bc9005e02f8cb6800f017c007800123f632da000c007001e141c000802909b5001e00b80070056001c00cc0192581005e0038507001e0ba402b80011bf1001e0008e2d001e005c02480210a0e001c476800101ba0a44016803d00c62aec243805d161234fc18a8d1f026e13d467a85ad1da63cd40cb8d050eae4b143c78649003e0c9c073924f25d21ca202ec00f002e0a44000805d00f6347c6c8407b80ba13dc0078507000e23b40168063090e2aec010803d002e0a440008d8902ae1b3c22b805903e62fdc3198a991b7e073483c405d804200b400b800f0b5a07448418097117900b600b80010e1a339200bc021001e141c00388ed0002005c054803d002601746958e2509ee0c246ba81970b5a00b4962405d802e003c003850711da018c243808a802f000471680211cba005c007801300ba0c2403d4017800238dc0078507000e23b42248029002e13546478045227a341412a80590a25005e0008e37011a005c0078045002644f41878487000e1124000800f1c1e36fc14f825500b2026a00bc00f008a07cc283800711da000489e808f094207a400b891e811f004c00080f4811b003c00081250942022e331808c80f700040078c9b008a0c3a02ec001024a3a846c440218002))) (q (q (ReplayFast.packedGroup 6 0xd4310870d259204b201bc041011e00dc033802b09da015401a805b01ca43ec3af877d223601ec0d883c301e2005a020c02b09da00dc020913d0172071c07d808f04c601ea020c08f0056013c02a803700ce010402d80b501ca005c09f810921f5019e0158065a24e024202ac065016a00ac02a803723d603ec03d813b0069019601a8621000a0ba402a802b006e05a403d805b1fe21d7c3b082631e221fa43a480fb2312005c57985b3090e4a5c048405580560154080810d0dd602d401a84fd02d23014789886e80ab068c01a86210c92007422280c6805700ac023c51501d900de28a809a806b145402a803701fa0194277822b006a03ec3878bbf05820a242c8858106fe4b2a01ac04700c608ac06080b502d201e402d803504ee087c04d832304661e4c7358e952669011e023806516ee0324334404780ca4b6403182df008e03ea032c065038e03ec0d88063008f011c03d4065837a0392031c2b905d201f406f4037806e019407e8ea300ab00ac076404781820b8c05a841d05a6042a01bc065008e015401b8047256e138c03185171c49018e03380631c6d019e8c4804680c70fe46e38047006e391c09084ff093212ba01bc047256e138c01b92eb1c6e051c96484b30a3a19247168063083a0eda031c06709f6021a01bcc850cc2129c02392b7028e462471b84b100c61d8c3c780371c3e37ac0e8841d0112360c17392668113070c95540378ec21fdc03384fb091611dc8f885f10aa600da031d0fb1bf100de01b875f0ec21fa43a490d3011204dc0314047808e00ac67240478e0e011a032c065002d01e6083815080cb3c3c70b40638ad609cc29a826f0c19015615f805480b30d4c1af807906d101562588166808f12c432b85e109124722015c055008e018c04d802b065e011c0b68047005601647fb80e480b300f4023805f00c6026c8708bf700f5011e95a802b805600f402c80472166018c6bb404780ca0164023806314b6362a032c06500b30164184805f00b200ac86280b480b30534023802b0126195c02c90c5013e1d44735915103a2377204fd37f23c5024e52d804680cb018c04d4059813e37ca023c07f008e27240b4404780b200ac02380651bba374c0ab803d04c2024a032c02b00ca027e86787511cd6075c8b282d31c4d01961848058808f016401580470b9638b407e90c51c8e347c96b85ff0935011e02c8157008e00ac032809f219e136472f87590ea214d437a879b046a0c8408c80e1154601ea04fc065005600f46ee81391bf101961398064812742cc6f9406580b2055c023802b219e13643ac87550a6a1e6c3f58809090e115c08a8189043e0a6a02cc0631aee018c0988d908057019402b80e500ca018c0158f05013900ae015806500b2024c0c68bf70119024e184812880b3055c023903b095a153423584e7013e180c00e402b80ca13f403180ef012602dc0e8824b1056109c015805903120912032c05500ca02c40318f051b0902c699d8e410a9202f2032c4fd00aa0a9c032933b1c4101960318f051add015603280550162095c0e58117037214ea058c05b00c6026c6c284df04ae417c0e581d31aca35540d38bd103c20f3202ac06522920154031809b1fe2129c3af8b931ad9015603180c10162015404d84dd268215142c18d650b1a43ec0d9875f1afe3f2492d40558a9a01543e5814a816301ec99d8d5480cb023c0318c35267631ec0328c551ede11f4622406580c630d40328c8502aa02c40d080c5230231aa062c063186a023c99d817318f502c60478063186a4cec63d803d00ca32146228c7118e603441de406580c630d4047933b18f611240328c451ede315423c812f18d501960318c3508fa023a031c06326c202c40328df30162019406b8ded09f6112c99f8065016203140318e671b2e129c6e9805b007237e47a487590ea21cd47358159202d035e27d80c500ca02c4060823d091604941698ddc818b02c40328c55018a019405880d71e0a37748628dec81af4ad403140c580ca02c46f94065818a019418f8e26818b018c95a831f1e6a1d4473590fb18fd02f632d9175099e2132032c2d3028a3cd2031c0b101ca3cd43a88e6b00c60b4c8b2406381ae03dc05880c101ca023c04880b5032e3cd43ac87510eaa1e6c735876d028603ec14f84b700c605bc8a880bd0ffa1fec3d4886b10aa420c1be80c500ca198c1c98a2d0b8209fc1bc847082df02c40e880e48287397405a40f79e0a023c06bc0b11e921d4473590fb01c9032e25584e5255a15142e085d30bc603cc57e862c8163050c06580fd02de1d4473580b109fa21bc40280b4819700e40568143007203dc06590b30169032e0a180f702f6024405887511cd645440e584fb08961d6439a805b0072032c03d80d71d1e005a065c4ab1fba032c00b417b828611e43e280b481ef050c07b8091028611e421280b481ef050c07b80172352017a07bc1430eb21e6c05880f70122399c9a0807a81ef11e42e58efb016a09dc07b416f828605bc07d925d0ee202447fc801682df050c058828904fa04748f18e670119059e27091c90cae178483741438286059c9a0816f1fd638820b7c14309be059c8d38535034e160c0588feb02de122c77e819d1e8638620b7d3611fd6389a0b3c1430162399c25893331b59050e85080b0824b00e47f087b90ebe) (ReplayFast.packedGroup 6 0x13402880a1000a007c008800b00060284002807100de05240464011872215e40088fe8803f007c04e814900b9004630c87830e0a1cd48f48011098100be00591d5059e39ec0e580fb009a01440178003007e01c4045808d01c62cb201fc619072215e415487af0f621e5c382817102ea064c006801f013a41642e58080804f002c01f80030a06009c174807d00ee056a01fc70d01fa000c7be80e5007e024474f82b5025900fe0058017005a0284002803f0fce1ecc245805e807f1124866402d800601ea00dc02d0e2a1b7c01f4019800e03b2007c00b0142001400780e48007002c00d800303b6069c81540038a2a000c04880ff00161514174807d0142106433184ab019e15a42b9812b02c20d441a78fce8007011c001851500321c0c37c82e900fa033c020803581fa00d402f40418016039c8058a448033198c28a82e900fa033c00c800b0a0629142fb8059081a0d0a00cc5150b0600f4048800300320354061803508e500f62a284e50b15006600585150032000c0508005008e00f45fc805e807b02fc01a805c803315245f740038016160c174851500fa058c05080050512001c32e84eb01be45d4383860b197603ec5e882b30a6a15142e086350312024423180a70082035400c8503000500d600580a1050a0012019c00b16560012016c0a5001714540054005800a2e2c047402b86c601cc18540138a023e7a003c01300020bd407282a100f600a4003807f05d2000417a82a107560e44015802d0aae215c00b8277126100b60148391083a25ac0158029000e01fc20e82e905420eac78b8eab1f3a005c13b81cf13d500ae1eb80019d4600040728017005600a4150907d1fca024403d808f08921342015c001012e03740de812280030004009c0630169003e09f809a800300a4003841d05420eac01580010dd21594971893311e609dc09f801e80031c1c014841d000e0a841d5802d12c20c44000890305d200ac03f8013021e26141ab83a71d56103c3518e7b0d121a1c365835f06ba3e741a2855f0bf224cc31c807b12f225fc13b897d02f2003a016c00705d201fc0f983ab0aae1c1c01a8eab088e00cc1a88177005900d60f9800700fe0eac1748557080e1024019802d805a24bc176894e80671954246402d805a0ed449c82ed12b900b605d893080570eac4a087070aca215c1fb402980520b7c07d40299716004a011c30b00e607ac0da401380263a8c021401380260624015832100520014011802d00aa00cc0d7806701b614648c38768806700a40028023005a015409f822b005603ac03c856525c6217c9638335067a0d3c33d83a302260ae402b8277083a269a016c1bd002700ac01180eb2196004c46f82fc8027008c014800500aa004c01680788027002c099805700520014865804304ee00ac19080230066004a016c70f001627c42c780670a6a1dea015c02b05be01e2015cea30086008c191802b1f96015a015cea3008600a4002827700460c8c019800b26121e6c3a6933d14b6013c74480868053419400540239d42016a009c0892611003e004877b003d002600380fb011e002c009806b014a003c0ae800911da07040d78091095a1504822936d13e63e2c1468229029e03a404a400f811e05b4047800b001e001c07d828911d9003e007808f1e0a024401580ed011e004c2a4809b1dae01ea007c08f0016008c04782470122003c0098535000e03ec5ec8289006a00a477e8463090e170412d4029811e001c07d8bd9051200d400985470a7e091c048800b070a14d409a815e801f023c00583850026001c07d800f005214fc2a385e102bd00a6047800b004723b40b64007807a001c01181650059008e01e8007008a024417480f9004600a408182ba808b00f40118e8d005100f6011800b0026012400b803d01da005c009800b008a066c24385eb012214d423185c1070a193a022c013008a00f4009853501da066c77e404991da01162a280908047008c2a48013011d00ee8a480908047023c06c800b03e63c1404888ed075608ac0098737014200ec19d8045004601b404d832312c2107405a403b8076066c0cc80988077002c782809111da004c2a3853f0076033c85b403b802600ec2c483ab00160284782809111da13ac1158535058619142e0846301d900ee00583ab04560284161800b1e0a024447683ab0456004c39b8535138e0c8c04c865308c5002600584e924ea024427788ec800704fc00180ed0ee2424c3aa80090eda00ea001c48b00060122044c13f0f321e6c3b7874d0406002411d4005800a3082043c0051a8101e60028d3280cf0014683405b800a33da02bc0051a5901560028d16809f001469d4043800a348a003c005000d010604c81ad01a5004e782800b002623b4048401380263c148ba84d701220364059401380823c14009800b11da003c07a8670808300f400b800b014202d4005816d11da057407d80a100ae039420e84ef24ea06240229377227a026c03d832307220f0440f403da6ba002a01bc03701aa047404b4037806a034c0c58098806b04740c6808a80170014005402b807a010c00c4005800a3a8401540258d3200942b6401ba3d63ff2002c51500aa03940158037008a019c0209189027a00d427e8621002e02d42e580050035010601b8035005613f431080fb008202d400289548083)) (q (ReplayFast.packedGroup 5 0x3c255854509ca460c003800303e600042b492830ae604ac2978031007a0e1c38580fb003220c2007c001092a00dc3a040098002145401f4005800200ea001c02b000200ec0198009006a005c01c80ad000200ec01980350012005c01c803f012200942728013004e1d6400284691fba17045d28020800319547878001220a0004216843d0512006c1ef8cbb099e003c001802d0085006e00083ab00520a24011870f1d5e13ac50386430c7e162c01e861f0c3a170429a80911dd6118c07a40019e1e13ac00380010e0e103438f80af0036044400f85e88077145401f8064806f01042fd801c806b002406a403180fe0582002c4ad000900ae0a08004804b012c0024023800e00da00bc007012d004e00480c2802300440068026802314540154007800e017c0228034800f001c8aa8010800f024401f8007002303b400880e50026009c01d80092122005a009d1490122433c01380112292024401f806901ca00242458053006202a423780eb0eb21d443aa87d90fe61d243f588c9104e40bc4048273026e14d42e086a5057a3e4c93480fb020a0c8420e8f7d078e2e5c8f392a90da216c423d40118022014c237854902aa0092008c46f2292024401f84eb037215240aa8bed0b1a004c49a400b80223bc2001c0030046002a022c00316ea002a00ec0030039010e1cc800a8083054c005403f8016000c07c4035948a002a017c0cd001500b603a800a8057000c05b4027800602d200fc0030585006600182cc8027077c00540118a02002a007c00b000600aa006c0130015000e7f5800b001a475416780a1000a0044018800300f6397408d400d801a201407e800d05d20064008800308f2003c25e844b01464524065805d10961d6c18d400f801e00340088479012212ac013400f80be007c005800301420014030800f00f5007e008800d08f202440c8809a801f0044001830c801b003428a80e4801b14540168515001a003c07d400da23a0032007c00b00220284002812724b500360058011031a028400285150062000c07e80ab0eb21d4439a8e69001e024408f8035039e089c88d8313090e003404d92770aba007c00b8293051e450407d82cf055e40947e081bb03920c1200fc00b0022047c0508005006202ac3ab878f0eb21e6c17485cb204e08e472f86a701061f7c0ff400f8a2a007c27290fd00160284002801100be0184225818d006202ac3aa876d0e921d4404d800f22ee036c0428487045a009e7ee8016803f002c050800500220634018851501561d44734849522363cdc04d401983da01f2008c51501da1c34005801901da009c7a691eb01fa002c0178f7d01f6) (q (ReplayFast.packedGroup 1 0x174c8c18005000248fc58b801d01f600640b583e51fb2082c108803d005e42541e240078012001c26f8090800f002c04840038012004400285150122) (ReplayFast.packedGroup 0 0x3800d00060394003854509ca12ac2338015001a15cc07992ad0bc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32132 : (runProg 6 (evenMask 217) (s32132,get4 s32132 0) p32132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h47 h52 h55 h72 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32132 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z799 u8 8),(R Z5315 u22 22),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1566 27),Z6719,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2685 116),Z7509,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z149,Z3883,Z149,Z149⟩,⟨(R Z1014 u52 52),Z5962,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1814,Z6860,Z1814,Z1814⟩,(R u121 Z2934 121)⟩,⟨⟨Z483,(R (R Z4756 u8 8) u72 72),Z483,Z483⟩,⟨Z1238,Z6136,Z1238,Z1238⟩,⟨(R u101 Z1988 101),Z7059,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 Z3195 128)⟩,⟨⟨Z666,(R (R Z4855 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1422 91),(R (R Z6341 u55 55) u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z7249,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5362,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1628 u64 64),(R (R Z6746 u55 55) u119 119),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2753,(R (R Z7650 u55 55) u119 119),Z2753,Z2753⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4012 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u116 Z1035 116),Z6018,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z1853 108),Z6920,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u27 Z515 27),(R (R (R Z4777 u8 8) u72 72) u112 112),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1307,Z6190,Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z7092,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z698,Z4911,Z698,Z698⟩,⟨(R Z1494 u85 85),(R (R Z6394 u55 55) u119 119),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u47 Z2395 47),(R (R Z7318 u55 55) u119 119),(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z914,(R Z5439 u22 22),Z914,Z914⟩,⟨(R u128 Z1650 128),Z6771,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2802,(R (R Z7766 u55 55) u119 119),Z2802,Z2802⟩⟩,⟨⟨Z300,Z4126,Z300,Z300⟩,⟨Z1141,Z6058,Z1141,Z1141⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6951,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z577,(R (R (R Z4802 u8 8) u22 22) u72 72),Z577,Z577⟩,⟨(R u27 Z1364 27),Z6237,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2145 108),(R (R Z7143 u55 55) u119 119),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3343⟩,⟨⟨Z714,Z5076,Z714,Z714⟩,⟨(R Z1521 u22 22),(R (R Z6525 u55 55) u119 119),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2541,(R (R Z7368 u55 55) u119 119),Z2541,Z2541⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z945 27),(R Z5568 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1736,(R (R Z6804 u55 55) u119 119),Z1736,Z1736⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u65 Z437 65),Z4448,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z6107,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1934 101),(R (R Z7007 u55 55) u119 119),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z612,(R (R Z4827 u8 8) u72 72),Z612,Z612⟩,⟨(R u91 Z1389 91),(R (R Z6288 u55 55) u119 119),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2251 108),Z7194,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3385⟩,⟨⟨Z758,(R Z5169 u124 124),Z758,Z758⟩,⟨Z1543,Z6592,Z1543,Z1543⟩,⟨(R u116 Z2580 116),Z7435,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z803 u8 8),Z5327,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),Z6728,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R u116 Z2694 116) u124 124),Z7528,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3979 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1021,Z5972,Z1021,Z1021⟩,⟨Z1819,Z6889,Z1819,Z1819⟩,(R u121 Z2940 121)⟩,⟨⟨Z497,(R (R (R Z4761 u8 8) u72 72) u112 112),Z497,Z497⟩,⟨(R Z1251 u72 72),Z6160,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2017,Z7068,Z2017,Z2017⟩,(R u128 Z3199 128)⟩,⟨⟨Z671,(R (R Z4862 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1428 91),Z6354,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u110 Z2374 110),Z7262,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z878 u85 85),(R Z5375 u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1634,Z6752,Z1634,Z1634⟩,⟨(R (R Z2776 u22 22) u38 38),Z7664,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z247,(R (R (R Z4024 u8 8) u72 72) u112 112),Z247,Z247⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z6022 u55 55) u119 119),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z1857,(R (R Z6930 u55 55) u119 119),Z1857,Z1857⟩,(R u121 Z2977 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4782 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1330,Z6202,Z1330,Z1330⟩,⟨(R u121 Z2093 121),Z7110,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z702,Z4946,Z702,Z702⟩,⟨(R Z1499 u85 85),Z6456,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u47 Z2404 47),Z7335,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,(R Z5450 u22 22),Z922,Z922⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6781,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2859,(R (R Z7815 u55 55) u119 119),Z2859,Z2859⟩⟩,⟨⟨(R Z326 u5 5),Z4152,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1145 u85 85),Z6070,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1892 101),Z6973,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4809 u8 8) u22 22) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1371 27),Z6246,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z7174,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,Z3353⟩,⟨⟨Z718,(R Z5090 u22 22),Z718,Z718⟩,⟨Z1527,Z6538,Z1527,Z1527⟩,⟨Z2559,Z7399,Z2559,Z2559⟩,Z3574⟩⟩,⟨⟨⟨Z113,Z3862,Z113,Z113⟩,⟨(R u91 Z977 91),(R Z5636 u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1761,Z6826,Z1761,Z1761⟩,(R u57 Z2917 57)⟩,⟨⟨Z455,(R (R Z4733 u8 8) u72 72),Z455,Z455⟩,⟨Z1201,Z6112,Z1201,Z1201⟩,⟨(R u101 Z1938 101),Z7039,(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z3155⟩,⟨⟨Z634,(R (R Z4836 u8 8) u72 72),Z634,Z634⟩,⟨(R u91 Z1393 91),Z6301,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z7207,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3412⟩,⟨⟨(R Z772 u111 111),(R Z5191 u124 124),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1547,(R (R Z6596 u55 55) u119 119),Z1547,Z1547⟩,⟨Z2585,Z7445,Z2585,Z2585⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z815,Z5340,Z815,Z815⟩,⟨(R u91 Z1591 91),Z6733,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u116 Z2698 116) u124 124),(R (R Z7537 u55 55) u119 119),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z176,(R (R Z3988 u8 8) u72 72),Z176,Z176⟩,⟨Z1027,Z5984,Z1027,Z1027⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6899 u55 55) u119 119),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u121 Z2944 121)⟩,⟨⟨Z504,(R (R Z4767 u8 8) u72 72),Z504,Z504⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6170,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7073,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3211⟩,⟨⟨Z676,(R (R (R Z4876 u8 8) u72 72) u112 112),Z676,Z676⟩,⟨(R u21 Z1455 21),Z6364,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R u110 Z2379 110) u112 112),(R (R Z7290 u55 55) u119 119),(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z898,(R Z5416 u124 124),Z898,Z898⟩,⟨(R u128 Z1641 128),Z6756,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2781,(R (R Z7695 u55 55) u119 119),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z4035 u8 8) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1133,Z6036,Z1133,Z1133⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6936,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4787 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1350,Z6222,Z1350,Z1350⟩,⟨(R u121 Z2106 121),Z7125,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3322⟩,⟨⟨(R u110 Z706 110),(R Z4956 u22 22),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1504,Z6464,Z1504,Z1504⟩,⟨(R u57 Z2490 57),Z7350,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z930,(R Z5469 u22 22),Z930,Z930⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6785,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R (R Z2884 u52 52) u55 55) u64 64)⟩,⟨⟨(R Z349 u72 72),(R Z4178 u124 124),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u21 Z1150 21),(R (R Z6094 u55 55) u119 119),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1896 101),Z6982,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z602,(R (R Z4814 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1380 91),Z6254,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u110 Z2162 110),Z7180,(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3372⟩,⟨⟨(R u47 Z733 47),(R Z5098 u22 22),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1533,(R (R Z6561 u55 55) u119 119),Z1533,Z1533⟩,⟨(R u116 Z2568 116),Z7408,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z985,(R (R Z5771 u112 112) u124 124),Z985,Z985⟩,⟨Z1773,Z6836,Z1773,Z1773⟩,(R u57 Z2925 57)⟩,⟨⟨Z469,(R (R Z4739 u8 8) u72 72),Z469,Z469⟩,⟨Z1219,Z6121,Z1219,Z1219⟩,⟨Z1958,Z7044,Z1958,Z1958⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z642 u5 5),(R (R Z4845 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1398 27),Z6312,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z7229,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3432⟩,⟨⟨(R Z776 u111 111),(R Z5209 u22 22),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1551,(R (R Z6622 u55 55) u119 119),Z1551,Z1551⟩,⟨Z2594,Z7458,Z2594,Z2594⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z829 u72 72) u112 112),Z5350,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,⟨(R u91 Z1598 91),Z6738,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7641 u55 55) u119 119),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4000 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u116 Z1031 116),Z5996,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u108 Z1849 108),Z6909,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z509,(R (R Z4771 u8 8) u72 72),Z509,Z509⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6178,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2060 u72 72),Z7083,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u128 Z3294 128)⟩,⟨⟨Z683,(R (R (R Z4887 u8 8) u72 72) u112 112),Z683,Z683⟩,⟨(R u21 Z1467 21),Z6370,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u47 Z2386 47),Z7308,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z908 u22 22),(R Z5432 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1646,Z6767,Z1646,Z1646⟩,⟨Z2792,Z7733,Z2792,Z2792⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4048 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1137,Z6046,Z1137,Z1137⟩,⟨(R u37 Z1879 37),Z6947,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z566,(R (R Z4797 u8 8) u72 72),Z566,Z566⟩,⟨Z1356,(R (R Z6226 u55 55) u119 119),Z1356,Z1356⟩,⟨Z2137,Z7134,Z2137,Z2137⟩,Z3337⟩,⟨⟨(R u110 Z710 110),(R Z5066 u112 112),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1512,Z6494,Z1512,Z1512⟩,⟨(R u121 Z2523 121),Z7359,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3539⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,⟨Z934,(R (R Z5490 u22 22) u112 112),Z934,Z934⟩,⟨Z1712,Z6796,Z1712,Z1712⟩,(R u116 Z2898 116)⟩,⟨⟨(R u1 Z408 1),Z4271,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1173 u55 55),Z6102,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z1902 101),Z6993,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z607 108),(R (R Z4822 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1384 91),Z6264,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),Z7190,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3378⟩,⟨⟨Z751,(R Z5120 u112 112),Z751,Z751⟩,⟨Z1537,Z6572,Z1537,Z1537⟩,⟨Z2574,Z7426,Z2574,Z2574⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1003,Z5954,Z1003,Z1003⟩,⟨Z1789,Z6845,Z1789,Z1789⟩,(R u121 Z2930 121)⟩,⟨⟨Z478,(R (R Z4752 u8 8) u72 72),Z478,Z478⟩,⟨(R (R Z1227 u8 8) u22 22),Z6126,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7054,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u128 (R u110 Z3187 110) 128)⟩,⟨⟨Z647,(R (R Z4851 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1402 27),Z6320,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z7238,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3437⟩,⟨⟨Z784,Z5235,Z784,Z784⟩,⟨(R u27 Z1558 27),(R (R Z6702 u55 55) u119 119),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2646 u119 119),(R (R Z7486 u55 55) u119 119),(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z800,(R Z5316 u22 22),Z800,Z800⟩,⟨(R u27 Z1570 27),Z6721,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2686 116),(R (R Z7510 u55 55) u119 119),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z161,Z3886,Z161,Z161⟩,⟨(R Z1015 u52 52),Z5966,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1815,(R (R Z6861 u55 55) u119 119),Z1815,Z1815⟩,(R u121 Z2935 121)⟩,⟨⟨Z484,(R (R Z4757 u8 8) u72 72),Z484,Z484⟩,⟨Z1242,Z6137,Z1242,Z1242⟩,⟨(R u101 Z1997 101),Z7060,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 (R u110 Z3196 110) 128)⟩,⟨⟨Z668,(R (R (R Z4856 u8 8) u72 72) u124 124),Z668,Z668⟩,⟨(R u91 Z1423 91),(R (R Z6342 u55 55) u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z7254,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z5370 u124 124),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1629 u64 64),Z6748,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2754,Z7652,Z2754,Z2754⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4016 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1036,Z6019,Z1036,Z1036⟩,⟨(R u116 Z1854 116),Z6922,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4778 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1324,Z6194,Z1324,Z1324⟩,⟨(R u57 Z2070 57),(R (R Z7093 u55 55) u119 119),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z699,(R Z4922 u22 22),Z699,Z699⟩,⟨(R Z1495 u85 85),(R (R Z6396 u55 55) u119 119),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u47 Z2398 47),Z7332,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z918,(R (R Z5440 u22 22) u124 124),Z918,Z918⟩,⟨(R u128 Z1651 128),Z6776,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2803,Z7773,Z2803,Z2803⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4128,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1142 u85 85),Z6062,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1889 101),Z6956,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z582,(R (R (R Z4803 u8 8) u22 22) u72 72),Z582,Z582⟩,⟨(R u27 Z1367 27),Z6238,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u110 Z2150 110),Z7149,(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3347⟩,⟨⟨(R u110 Z715 110),Z5077,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1522 u22 22),(R (R Z6526 u55 55) u119 119),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2547,Z7374,Z2547,Z2547⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3859,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z954 27),(R Z5591 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1737 u38 38),Z6819,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u65 Z441 65),(R Z4460 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z6108,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1935 101),(R (R Z7014 u55 55) u119 119),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z618,(R (R Z4828 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1390 91),Z6293,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2253 108),Z7199,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3386⟩,⟨⟨Z761,Z5171,Z761,Z761⟩,⟨Z1544,(R (R Z6593 u55 55) u119 119),Z1544,Z1544⟩,⟨(R u116 Z2581 116),Z7441,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z804,Z5328,Z804,Z804⟩,⟨(R u91 Z1585 91),(R (R Z6729 u55 55) u119 119),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7529 u55 55) u119 119),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z3980 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u116 Z1022 116),Z5973,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1822,Z6891,Z1822,Z1822⟩,(R u121 Z2941 121)⟩,⟨⟨Z498,(R (R Z4764 u8 8) u72 72),Z498,Z498⟩,⟨(R Z1252 u72 72),(R (R Z6161 u55 55) u119 119),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2028,Z7070,Z2028,Z2028⟩,(R u128 (R u110 Z3200 110) 128)⟩,⟨⟨Z672,(R (R Z4864 u8 8) u72 72),Z672,Z672⟩,⟨(R Z1446 u124 124),Z6357,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R u110 Z2376 110) u112 112),(R (R Z7263 u55 55) u119 119),(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z883,(R Z5401 u112 112),Z883,Z883⟩,⟨Z1635,Z6753,Z1635,Z1635⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7665 u55 55) u119 119),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4028 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z6024 u55 55) u119 119),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6932,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1331,Z6203,Z1331,Z1331⟩,⟨(R u121 Z2096 121),Z7115,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3317⟩,⟨⟨Z703,(R Z4953 u22 22),Z703,Z703⟩,⟨Z1500,Z6460,Z1500,Z1500⟩,⟨(R u47 Z2406 47),Z7340,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,(R (R Z5457 u22 22) u112 112),Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6782,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2875⟩,⟨⟨Z343,Z4154,Z343,Z343⟩,⟨(R Z1146 u85 85),Z6072,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1893 101),Z6974,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z3105⟩,⟨⟨(R u108 Z595 108),(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1377 27),Z6248,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2157 108),Z7176,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3355⟩,⟨⟨Z724,(R Z5091 u22 22),Z724,Z724⟩,⟨Z1528,Z6540,Z1528,Z1528⟩,⟨Z2560,Z7401,Z2560,Z2560⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z979 91),(R Z5656 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1762,(R (R Z6827 u55 55) u119 119),Z1762,Z1762⟩,(R u57 Z2918 57)⟩,⟨⟨Z459,(R (R Z4734 u8 8) u72 72),Z459,Z459⟩,⟨Z1206,Z6113,Z1206,Z1206⟩,⟨(R u110 (R u101 Z1939 101) 110),Z7041,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,Z3158⟩,⟨⟨Z637,(R (R Z4838 u8 8) u72 72),Z637,Z637⟩,⟨(R u27 Z1395 27),Z6302,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7212,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3413⟩,⟨⟨(R Z773 u111 111),Z5197,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1548,Z6618,Z1548,Z1548⟩,⟨Z2586,Z7450,Z2586,Z2586⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3694,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z825 u72 72) u112 112),Z5341,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,⟨(R u91 Z1592 91),Z6734,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7543,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z177,(R (R (R Z3992 u8 8) u22 22) u72 72),Z177,Z177⟩,⟨(R u116 Z1028 116),Z5986,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6903,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u121 Z2945 121)⟩,⟨⟨Z506,(R (R Z4768 u8 8) u72 72),Z506,Z506⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6172,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7074,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z677,(R (R (R Z4884 u8 8) u72 72) u112 112),Z677,Z677⟩,⟨(R u21 Z1456 21),Z6366,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u110 Z2380 110),Z7299,(R u110 Z2380 110),(R u110 Z2380 110)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z904 u22 22),Z5417,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u128 Z1642 128),Z6761,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2784,(R (R Z7703 u55 55) u119 119),Z2784,Z2784⟩⟩,⟨⟨Z290,(R (R Z4036 u8 8) u72 72),Z290,Z290⟩,⟨Z1134,Z6038,Z1134,Z1134⟩,⟨(R u108 Z1862 108),Z6938,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4788 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1351,Z6223,Z1351,Z1351⟩,⟨Z2112,(R (R Z7126 u55 55) u119 119),Z2112,Z2112⟩,Z3325⟩,⟨⟨(R u110 Z707 110),(R Z4964 u22 22),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1506,(R (R Z6485 u55 55) u119 119),Z1506,Z1506⟩,⟨(R u57 Z2493 57),(R (R Z7351 u55 55) u119 119),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z931,(R (R Z5470 u22 22) u124 124),Z931,Z931⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6790,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z350 u72 72),(R Z4180 u124 124),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u21 Z1151 21),(R (R Z6095 u55 55) u119 119),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1898 101),Z6989,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z603,(R (R Z4815 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1381 91),Z6258,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2170,Z7185,Z2170,Z2170⟩,Z3373⟩,⟨⟨(R u47 Z739 47),(R (R Z5099 u22 22) u124 124),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1534,(R (R Z6562 u55 55) u119 119),Z1534,Z1534⟩,⟨(R u116 Z2570 116),(R (R Z7409 u55 55) u119 119),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z989,Z5882,Z989,Z989⟩,⟨Z1786,(R (R Z6837 u55 55) u119 119),Z1786,Z1786⟩,(R u57 Z2927 57)⟩,⟨⟨Z471,(R (R Z4740 u8 8) u72 72),Z471,Z471⟩,⟨(R (R Z1222 u8 8) u22 22),Z6122,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u37 Z1959 37),Z7045,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z643 u5 5),(R (R (R Z4846 u8 8) u72 72) u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1399 27),Z6314,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z7230,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3433⟩,⟨⟨Z777,(R Z5210 u22 22),Z777,Z777⟩,⟨Z1552,(R (R Z6623 u55 55) u119 119),Z1552,Z1552⟩,⟨(R (R Z2616 u52 52) u55 55),(R (R Z7459 u55 55) u119 119),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z830,Z5352,Z830,Z830⟩,⟨Z1606,Z6739,Z1606,Z1606⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7643,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4004 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1032,Z5998,Z1032,Z1032⟩,⟨(R u116 Z1850 116),Z6914,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2949 57)⟩,⟨⟨Z510,(R (R Z4772 u8 8) u72 72),Z510,Z510⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6185,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2061 u72 72) u112 112),Z7085,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,(R u128 Z3299 128)⟩,⟨⟨Z685,(R (R (R Z4898 u8 8) u72 72) u124 124),Z685,Z685⟩,⟨Z1470,Z6372,Z1470,Z1470⟩,⟨(R u47 Z2388 47),Z7310,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z909 u22 22),(R Z5433 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u128 Z1647 128),Z6768,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2797,Z7738,Z2797,Z2797⟩⟩,⟨⟨(R Z296 u72 72),Z4066,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1138,Z6048,Z1138,Z1138⟩,⟨(R u37 Z1880 37),Z6948,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z567,(R (R (R Z4799 u8 8) u22 22) u72 72),Z567,Z567⟩,⟨Z1357,(R (R Z6228 u55 55) u119 119),Z1357,Z1357⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z7135 u55 55) u119 119),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3339⟩,⟨⟨Z711,(R Z5070 u124 124),Z711,Z711⟩,⟨Z1513,Z6496,Z1513,Z1513⟩,⟨(R u121 Z2525 121),(R (R Z7360 u55 55) u119 119),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3837,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z935,(R (R (R Z5491 u22 22) u112 112) u124 124),Z935,Z935⟩,⟨Z1726,Z6797,Z1726,Z1726⟩,(R u128 Z2899 128)⟩,⟨⟨(R u1 Z411 1),(R Z4303 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1180,Z6104,Z1180,Z1180⟩,⟨(R u101 Z1904 101),(R (R Z6999 u55 55) u119 119),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z609 108),(R (R (R Z4823 u8 8) u72 72) u124 124),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1385 91),Z6282,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2200 108),Z7191,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3380⟩,⟨⟨Z752,Z5123,Z752,Z752⟩,⟨Z1538,Z6589,Z1538,Z1538⟩,⟨Z2577,Z7431,Z2577,Z2577⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,Z5957,Z1006,Z1006⟩,⟨Z1799,(R (R Z6846 u55 55) u119 119),Z1799,Z1799⟩,(R u121 Z2931 121)⟩,⟨⟨Z480,(R (R (R Z4753 u8 8) u22 22) u72 72),Z480,Z480⟩,⟨Z1228,Z6130,Z1228,Z1228⟩,⟨(R u37 Z1971 37),Z7056,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 Z3188 128)⟩,⟨⟨Z656,(R (R (R Z4852 u8 8) u72 72) u112 112),Z656,Z656⟩,⟨(R u27 Z1403 27),Z6337,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2294 37),Z7239,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3441⟩,⟨⟨Z787,(R (R Z5295 u112 112) u124 124),Z787,Z787⟩,⟨(R u27 Z1559 27),(R (R Z6704 u55 55) u119 119),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2674 116),Z7502,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z801 u8 8),(R Z5317 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1571 27),Z6722,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2689 116),(R (R Z7520 u55 55) u119 119),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z3976 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1018,Z5968,Z1018,Z1018⟩,⟨Z1817,(R (R Z6881 u55 55) u119 119),Z1817,Z1817⟩,(R u121 Z2936 121)⟩,⟨⟨Z485,(R (R Z4758 u8 8) u72 72),Z485,Z485⟩,⟨Z1249,Z6138,Z1249,Z1249⟩,⟨(R (R Z2009 u111 111) u119 119),Z7065,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,(R u128 Z3197 128)⟩,⟨⟨Z669,(R (R Z4857 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1425 91),(R (R Z6343 u55 55) u119 119),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),(R (R Z7255 u55 55) u119 119),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z859 65),Z5371,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1631 u64 64),Z6749,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2755,Z7657,Z2755,Z2755⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4020 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6020,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u108 Z1855 108),Z6923,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u27 Z520 27),(R (R Z4780 u8 8) u72 72),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1326,Z6198,Z1326,Z1326⟩,⟨(R u57 Z2074 57),Z7108,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z700,(R Z4937 u22 22),Z700,Z700⟩,⟨Z1496,Z6449,Z1496,Z1496⟩,⟨(R u47 Z2401 47),Z7333,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,(R Z5443 u22 22),Z920,Z920⟩,⟨(R u128 Z1652 128),(R (R Z6777 u55 55) u119 119),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2804,(R (R Z7774 u55 55) u119 119),Z2804,Z2804⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4134,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1143 u85 85),Z6066,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1890 101),(R (R Z6957 u55 55) u119 119),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R Z588 u44 44),(R (R (R (R Z4806 u8 8) u22 22) u72 72) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1368 27),Z6240,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u110 (R u108 Z2154 108) 110),(R (R Z7150 u55 55) u119 119),(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,Z3351⟩,⟨⟨(R u110 Z716 110),Z5086,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1525 u22 22),Z6534,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2551,(R (R Z7375 u55 55) u119 119),Z2551,Z2551⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z967 91),(R Z5601 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1759,Z6820,Z1759,Z1759⟩,(R u116 Z2904 116)⟩,⟨⟨(R u65 Z443 65),(R Z4659 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z6109,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R (R Z7034 u55 55) u119 119),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,(R u121 Z3149 121)⟩,⟨⟨Z622,(R (R (R Z4831 u8 8) u72 72) u112 112),Z622,Z622⟩,⟨(R u91 Z1391 91),Z6294,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2258 108),(R (R Z7200 u55 55) u119 119),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3388⟩,⟨⟨Z764,(R (R Z5175 u112 112) u124 124),Z764,Z764⟩,⟨Z1545,(R (R Z6594 u55 55) u119 119),Z1545,Z1545⟩,⟨(R u116 Z2583 116),(R (R Z7442 u55 55) u119 119),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z806,Z5329,Z806,Z806⟩,⟨(R u91 Z1586 91),Z6731,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2696 116),Z7531,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z3982 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1025 116),Z5974,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1825,Z6892,Z1825,Z1825⟩,(R u121 Z2942 121)⟩,⟨⟨Z499,(R (R (R Z4765 u8 8) u72 72) u124 124),Z499,Z499⟩,⟨(R Z1253 u72 72),(R (R Z6162 u55 55) u119 119),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7071,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u110 Z3203 110)⟩,⟨⟨Z673,(R (R (R Z4865 u8 8) u72 72) u124 124),Z673,Z673⟩,⟨Z1447,Z6358,Z1447,Z1447⟩,⟨(R (R u110 Z2377 110) u112 112),Z7269,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z885,(R Z5412 u124 124),Z885,Z885⟩,⟨(R u128 Z1636 128),Z6754,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7685 u55 55) u119 119),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4032 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6030,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u108 Z1859 108),Z6934,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z550 91),(R (R Z4785 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1344,Z6204,Z1344,Z1344⟩,⟨(R u121 Z2100 121),(R (R Z7116 u55 55) u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3319⟩,⟨⟨(R u110 Z704 110),(R Z4954 u22 22),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1501,Z6461,Z1501,Z1501⟩,⟨(R u47 Z2444 47),(R (R Z7341 u55 55) u119 119),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R (R Z5466 u22 22) u112 112),Z927,Z927⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6783,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R (R Z2880 u52 52) u55 55) u64 64)⟩,⟨⟨(R Z347 u72 72),Z4156,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1147,Z6092,Z1147,Z1147⟩,⟨(R u101 Z1894 101),Z6979,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 Z598 108),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1378 91),Z6250,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2158 108),Z7177,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3357⟩,⟨⟨Z726,(R Z5094 u22 22),Z726,Z726⟩,⟨Z1530,Z6558,Z1530,Z1530⟩,⟨Z2561,Z7402,Z2561,Z2561⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z980 91),(R Z5691 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1763,Z6829,Z1763,Z1763⟩,(R u57 Z2923 57)⟩,⟨⟨Z463,(R (R Z4735 u8 8) u72 72),Z463,Z463⟩,⟨Z1208,Z6114,Z1208,Z1208⟩,⟨(R u110 (R u101 Z1940 101) 110),Z7042,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,Z3167⟩,⟨⟨(R Z639 u5 5),(R (R Z4839 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1396 27),Z6303,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R Z7213 u55 55) u119 119),(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3415⟩,⟨⟨(R Z774 u111 111),Z5206,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1549,Z6620,Z1549,Z1549⟩,⟨Z2587,(R (R Z7451 u55 55) u119 119),Z2587,Z2587⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z826 u112 112),Z5342,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u91 Z1596 91),Z6736,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2700,(R (R Z7544 u55 55) u119 119),Z2700,Z2700⟩⟩,⟨⟨Z181,(R (R Z3996 u8 8) u72 72),Z181,Z181⟩,⟨Z1029,Z5990,Z1029,Z1029⟩,⟨(R u108 Z1846 108),Z6905,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2946⟩,⟨⟨Z507,(R (R (R Z4769 u8 8) u22 22) u72 72),Z507,Z507⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6176,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2058 u112 112),Z7079,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R (R Z3263 u111 111) u119 119)⟩,⟨⟨Z679,(R (R (R Z4885 u8 8) u72 72) u112 112),Z679,Z679⟩,⟨(R u21 Z1461 21),Z6368,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R u110 Z2381 110) u112 112),Z7304,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z905 u22 22),(R Z5418 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1644,(R (R Z6762 u55 55) u119 119),Z1644,Z1644⟩,⟨Z2786,(R (R Z7710 u55 55) u119 119),Z2786,Z2786⟩⟩,⟨⟨Z293,(R (R (R Z4040 u8 8) u72 72) u124 124),Z293,Z293⟩,⟨Z1135,Z6040,Z1135,Z1135⟩,⟨(R u116 Z1863 116),Z6943,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2999⟩,⟨⟨(R u91 Z558 91),(R (R Z4789 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1354,Z6224,Z1354,Z1354⟩,⟨Z2117,Z7128,Z2117,Z2117⟩,Z3326⟩,⟨⟨Z708,(R Z5058 u22 22),Z708,Z708⟩,⟨Z1507,(R (R Z6486 u55 55) u119 119),Z1507,Z1507⟩,⟨(R u121 Z2516 121),Z7353,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,(R Z5472 u22 22),Z932,Z932⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6791 u55 55) u119 119),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u128 (R u116 Z2896 116) 128)⟩,⟨⟨Z352,(R Z4227 u112 112),Z352,Z352⟩,⟨Z1156,(R (R Z6096 u55 55) u119 119),Z1156,Z1156⟩,⟨(R u101 Z1899 101),(R (R Z6990 u55 55) u119 119),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u108 Z604 108),(R (R Z4816 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1382 91),Z6261,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 Z2188 47),(R (R Z7186 u55 55) u119 119),(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3375⟩,⟨⟨(R u47 Z742 47),(R Z5100 u22 22),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1535,(R (R Z6564 u55 55) u119 119),Z1535,Z1535⟩,⟨(R u116 Z2571 116),Z7424,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,Z5919,Z995,Z995⟩,⟨Z1787,Z6839,Z1787,Z1787⟩,(R u57 Z2928 57)⟩,⟨⟨Z472,(R (R Z4741 u8 8) u72 72),Z472,Z472⟩,⟨(R (R Z1224 u8 8) u22 22),Z6124,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7050,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R Z644 u5 5),(R (R Z4847 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1400 27),Z6317,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2276,Z7235,Z2276,Z2276⟩,Z3434⟩,⟨⟨Z780,(R Z5212 u22 22),Z780,Z780⟩,⟨Z1553,(R (R Z6624 u55 55) u119 119),Z1553,Z1553⟩,⟨(R u116 Z2623 116),Z7465,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z833 1),(R Z5360 u124 124),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1620,Z6740,Z1620,Z1620⟩,⟨(R u101 Z2732 101),Z7644,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z191,(R (R Z4007 u8 8) u72 72),Z191,Z191⟩,⟨(R u116 Z1033 116),Z6000,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1851,(R (R Z6915 u55 55) u119 119),Z1851,Z1851⟩,(R u57 Z2950 57)⟩,⟨⟨Z511,(R (R Z4773 u8 8) u72 72),Z511,Z511⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6186,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2062 u72 72) u112 112),Z7086,(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,(R u128 Z3305 128)⟩,⟨⟨Z688,(R (R Z4899 u8 8) u72 72),Z688,Z688⟩,⟨Z1476,Z6390,Z1476,Z1476⟩,⟨(R u47 Z2389 47),Z7312,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z910,(R (R Z5436 u22 22) u112 112),Z910,Z910⟩,⟨(R u128 Z1648 128),Z6769,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2800,(R (R Z7739 u55 55) u119 119),Z2800,Z2800⟩⟩,⟨⟨(R Z297 u72 72),Z4068,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1139,Z6054,Z1139,Z1139⟩,⟨(R u37 Z1883 37),Z6949,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z570,(R (R (R Z4800 u8 8) u22 22) u72 72),Z570,Z570⟩,⟨Z1358,Z6233,Z1358,Z1358⟩,⟨(R (R Z2140 u44 44) u46 46),Z7137,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3340⟩,⟨⟨(R u110 Z712 110),Z5072,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1516,Z6498,Z1516,Z1516⟩,⟨(R u121 Z2529 121),Z7362,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3840,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,(R (R Z5503 u22 22) u124 124),Z936,Z936⟩,⟨(R Z1734 u38 38),Z6798,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u128 Z2900 128)⟩,⟨⟨(R u1 Z417 1),(R Z4355 u22 22),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1182,Z6105,Z1182,Z1182⟩,⟨(R u101 Z1932 101),Z7001,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z610 108),(R (R Z4824 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1387 91),(R (R Z6285 u55 55) u119 119),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2205 108),Z7192,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3382⟩,⟨⟨Z753,(R Z5154 u124 124),Z753,Z753⟩,⟨Z1539,Z6590,Z1539,Z1539⟩,⟨(R u116 Z2578 116),(R (R Z7432 u55 55) u119 119),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3614⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨(R Z1011 u52 52),Z5958,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1812,Z6853,Z1812,Z1812⟩,(R u121 Z2932 121)⟩,⟨⟨Z481,(R (R Z4754 u8 8) u72 72),Z481,Z481⟩,⟨Z1229,Z6133,Z1229,Z1229⟩,⟨(R u47 (R u37 Z1973 37) 47),Z7057,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u110 Z3192 110)⟩,⟨⟨Z660,(R (R Z4853 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1404 27),Z6338,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2296 37),Z7245,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3443⟩,⟨⟨Z796,(R Z5313 u22 22),Z796,Z796⟩,⟨(R u27 Z1560 27),Z6716,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2676 116),Z7503,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z802 u8 8),(R (R Z5320 u22 22) u112 112),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1580 91),Z6723,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2692 116),Z7523,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z3978 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1019 116),Z5970,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1818,Z6886,Z1818,Z1818⟩,(R u121 Z2939 121)⟩,⟨⟨Z488,(R (R Z4759 u8 8) u72 72),Z488,Z488⟩,⟨(R Z1250 u72 72),Z6158,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2011,(R (R Z7066 u55 55) u119 119),Z2011,Z2011⟩,(R u128 (R u110 Z3198 110) 128)⟩,⟨⟨Z670,(R (R (R Z4861 u8 8) u72 72) u112 112),Z670,Z670⟩,⟨(R u91 Z1426 91),Z6353,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z7257,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z866 65),Z5372,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1632 u64 64),Z6750,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2764,(R (R Z7658 u55 55) u119 119),Z2764,Z2764⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R (R Z4022 u8 8) u72 72) u112 112),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z6021 u55 55) u119 119),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u116 Z1856 116),Z6924,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4781 u8 8) u72 72) u124 124),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1329,Z6200,Z1329,Z1329⟩,⟨(R u57 Z2076 57),Z7109,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨(R u110 Z701 110),Z4941,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R Z1498 u85 85),Z6450,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u47 Z2403 47),Z7334,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z921,(R Z5444 u22 22),Z921,Z921⟩,⟨Z1653,Z6779,Z1653,Z1653⟩,⟨Z2805,(R (R Z7794 u55 55) u119 119),Z2805,Z2805⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4136,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1144 u85 85),Z6068,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1891 101),Z6972,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1369 27),Z6245,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u110 (R u108 Z2155 108) 110),(R (R Z7170 u55 55) u119 119),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3352⟩,⟨⟨(R u110 Z717 110),(R Z5089 u22 22),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R Z1526 u22 22),Z6536,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2558,(R (R Z7395 u55 55) u119 119),Z2558,Z2558⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z971 91),(R Z5610 u112 112),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1760,Z6821,Z1760,Z1760⟩,(R u57 Z2915 57)⟩,⟨⟨(R u65 Z450 65),(R Z4684 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1199 u119 119),Z6110,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1937 101),Z7037,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z628,(R (R Z4834 u8 8) u72 72),Z628,Z628⟩,⟨(R u91 Z1392 91),Z6295,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2264 108),Z7205,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3390⟩,⟨⟨Z771,(R Z5177 u112 112),Z771,Z771⟩,⟨Z1546,(R (R Z6595 u55 55) u119 119),Z1546,Z1546⟩,⟨Z2584,Z7444,Z2584,Z2584⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z809,Z5338,Z809,Z809⟩,⟨(R u91 Z1590 91),Z6732,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u116 Z2697 116) u124 124),Z7536,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z175,(R (R Z3984 u8 8) u72 72),Z175,Z175⟩,⟨Z1026,Z5982,Z1026,Z1026⟩,⟨Z1831,Z6898,Z1831,Z1831⟩,(R u121 Z2943 121)⟩,⟨⟨Z501,(R (R Z4766 u8 8) u72 72),Z501,Z501⟩,⟨Z1254,(R (R Z6164 u55 55) u119 119),Z1254,Z1254⟩,⟨(R (R Z2034 u8 8) u38 38),Z7072,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u110 Z3204 110)⟩,⟨⟨Z674,(R (R Z4866 u8 8) u72 72),Z674,Z674⟩,⟨(R u21 Z1449 21),Z6362,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u110 Z2378 110) u112 112),(R (R Z7270 u55 55) u119 119),(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩,Z3472⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z887,(R Z5415 u124 124),Z887,Z887⟩,⟨Z1640,Z6755,Z1640,Z1640⟩,⟨(R (R Z2779 u22 22) u38 38),Z7688,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4034 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1132,Z6034,Z1132,Z1132⟩,⟨(R u116 Z1860 116),Z6935,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4786 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1347,Z6221,Z1347,Z1347⟩,⟨(R u121 Z2102 121),Z7119,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3321⟩,⟨⟨Z705,(R Z4955 u22 22),Z705,Z705⟩,⟨Z1503,Z6462,Z1503,Z1503⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),Z7343,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,(R Z5467 u22 22),Z929,Z929⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6784,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R (R (R Z2881 u52 52) u55 55) u64 64)⟩,⟨⟨(R Z348 u72 72),Z4172,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1148,(R (R Z6093 u55 55) u119 119),Z1148,Z1148⟩,⟨(R u101 Z1895 101),(R (R Z6980 u55 55) u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u108 Z600 108),(R (R Z4813 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1379 91),Z6252,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2161 110),Z7178,(R u110 Z2161 110),(R u110 Z2161 110)⟩,Z3359⟩,⟨⟨(R u47 Z728 47),(R (R Z5095 u22 22) u112 112),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1531,Z6560,Z1531,Z1531⟩,⟨(R Z2563 u52 52),Z7403,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z982 91),(R Z5736 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1765,Z6830,Z1765,Z1765⟩,(R u57 Z2924 57)⟩,⟨⟨Z466,(R (R (R Z4736 u8 8) u22 22) u72 72),Z466,Z466⟩,⟨Z1210,Z6116,Z1210,Z1210⟩,⟨(R u101 Z1941 101),Z7043,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4842 u8 8) u72 72) u112 112),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1397 27),Z6310,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7228,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3417⟩,⟨⟨(R Z775 u111 111),(R Z5208 u22 22),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1550,(R (R Z6621 u55 55) u119 119),Z1550,Z1550⟩,⟨Z2592,Z7453,Z2592,Z2592⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z827 u72 72) u112 112),(R Z5349 u124 124),(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨(R u91 Z1597 91),Z6737,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2706 37),(R (R Z7564 u55 55) u119 119),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z3999 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u116 Z1030 116),Z5994,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1847 116),Z6907,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2947 57)⟩,⟨⟨Z508,(R (R Z4770 u8 8) u72 72),Z508,Z508⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6177,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2059 u72 72) u112 112),(R (R Z7080 u55 55) u119 119),(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,(R u128 Z3292 128)⟩,⟨⟨Z682,(R (R (R (R Z4886 u8 8) u72 72) u112 112) u124 124),Z682,Z682⟩,⟨(R u21 Z1462 21),Z6369,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u47 Z2383 47),(R (R Z7305 u55 55) u119 119),(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z906 u22 22),(R Z5431 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u128 Z1645 128),Z6765,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2788,(R (R Z7730 u55 55) u119 119),Z2788,Z2788⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4044 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1136,Z6044,Z1136,Z1136⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6944 u55 55) u119 119),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z565,(R (R Z4795 u8 8) u72 72),Z565,Z565⟩,⟨Z1355,(R (R Z6225 u55 55) u119 119),Z1355,Z1355⟩,⟨Z2126,Z7129,Z2126,Z2126⟩,Z3327⟩,⟨⟨Z709,Z5065,Z709,Z709⟩,⟨Z1510,(R (R Z6488 u55 55) u119 119),Z1510,Z1510⟩,⟨(R u121 Z2519 121),Z7354,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z933,(R Z5477 u22 22),Z933,Z933⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6795,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u116 Z2897 116)⟩,⟨⟨Z406,(R Z4256 u22 22),Z406,Z406⟩,⟨(R u21 Z1160 21),Z6101,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1901 101),Z6992,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z606 108),(R (R (R Z4819 u8 8) u72 72) u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1383 91),Z6262,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2194 u44 44),Z7188,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3376⟩,⟨⟨Z745,Z5115,Z745,Z745⟩,⟨Z1536,Z6570,Z1536,Z1536⟩,⟨Z2573,Z7425,Z2573,Z2573⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1001,Z5923,Z1001,Z1001⟩,⟨Z1788,Z6840,Z1788,Z1788⟩,(R u57 Z2929 57)⟩,⟨⟨Z475,(R (R Z4751 u8 8) u72 72),Z475,Z475⟩,⟨(R (R Z1225 u8 8) u22 22),Z6125,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u37 Z1962 37),(R (R Z7051 u55 55) u119 119),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u128 Z3186 128)⟩,⟨⟨Z645,(R (R Z4849 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1401 27),Z6318,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R (R Z7236 u55 55) u119 119),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3436⟩,⟨⟨Z783,(R Z5218 u22 22),Z783,Z783⟩,⟨(R u27 Z1554 27),(R (R Z6701 u55 55) u119 119),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2630 116),(R (R Z7466 u55 55) u119 119),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z5361,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1627,Z6745,Z1627,Z1627⟩,⟨(R u101 Z2734 101),Z7649,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4008 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u116 Z1034 116),Z6017,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6918,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2951 57)⟩,⟨⟨Z512,(R (R Z4774 u8 8) u72 72),Z512,Z512⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6188,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2063 u72 72) u112 112),Z7087,(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R Z694 u46 46),(R Z4906 u22 22),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1483,(R (R Z6393 u55 55) u119 119),Z1483,Z1483⟩,⟨(R u47 Z2392 47),Z7317,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3791,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z911,(R Z5437 u22 22),Z911,Z911⟩,⟨Z1649,Z6770,Z1649,Z1649⟩,⟨Z2801,(R (R Z7746 u55 55) u119 119),Z2801,Z2801⟩⟩,⟨⟨Z298,Z4123,Z298,Z298⟩,⟨Z1140,Z6056,Z1140,Z1140⟩,⟨(R u37 Z1885 37),Z6950,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z576,(R (R (R Z4801 u8 8) u22 22) u72 72),Z576,Z576⟩,⟨(R u27 Z1362 27),Z6236,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z7142,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,Z3341⟩,⟨⟨(R u110 Z713 110),Z5075,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1519,Z6522,Z1519,Z1519⟩,⟨Z2537,Z7367,Z2537,Z2537⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z941 27),Z5521,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1735 u38 38),Z6803,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2901⟩,⟨⟨(R u1 Z424 1),Z4382,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1195 u85 85),Z6106,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z7006,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u108 Z611 108),(R (R Z4826 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1388 91),(R (R Z6286 u55 55) u119 119),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2222 u111 111),Z7193,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3384⟩,⟨⟨Z755,(R Z5165 u112 112),Z755,Z755⟩,⟨Z1540,Z6591,Z1540,Z1540⟩,⟨(R u116 Z2579 116),Z7434,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R Z1012 u52 52),Z5960,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1813,(R (R Z6854 u55 55) u119 119),Z1813,Z1813⟩,(R u121 Z2933 121)⟩,⟨⟨Z482,(R (R Z4755 u8 8) u72 72),Z482,Z482⟩,⟨Z1236,Z6134,Z1236,Z1236⟩,⟨(R u101 Z1985 101),Z7058,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u110 Z3194 110)⟩,⟨⟨Z665,(R (R Z4854 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1421 91),Z6339,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),(R (R Z7246 u55 55) u119 119),(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3445⟩,⟨⟨(R Z798 u8 8),(R Z5314 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1564 27),Z6717,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2680 116),Z7504,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32132 ok32132)
