import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s34870 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 131956428898400) (lf 125906229469349) (lf 125906229469349)) (node (lf 35737953509409) (lf 1062947927880466446) (lf 35737953509409) (lf 35737953509409)) (node (lf 61029808365639) (lf 8117450194722365145136) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 96217938927759) (lf 1144021517937393688) (lf 96217938927759) (lf 96217938927759)) (node (lf 7315267629) (lf 7379562406379015110684) (lf 7315267629) (lf 7315267629)) (node (lf 876635) (lf 5369200691) (lf 876635) (lf 876635)) (lf 139104396091621)) (node (node (lf 12416458905) (lf 878307492533633076) (lf 12416458905) (lf 12416458905)) (node (lf 132504104607889) (lf 8265042159511796252716) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134471) (lf 7231916385199915925512) (lf 14430134471) (lf 14430134471)) (lf 8389566565)) (node (node (lf 855771900802187414) (lf 131956831969382) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953526425) (lf 9372062992111659581512) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976408625308) (lf 882790193923850266) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 140204578824383))) (node (node (node (lf 873787397950718084) (lf 3391859) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745435815) (lf 7084360455804573614104) (lf 11745435815) (lf 11745435815)) (node (lf 1614019) (lf 806241101060374560) (lf 1614019) (lf 1614019)) (node (lf 15504023721) (lf 1071964470836232252) (lf 15504023721) (lf 15504023721))) (node (node (lf 96767761850510) (lf 1144021518205829148) (lf 96767761850510) (lf 96767761850510)) (node (lf 61027123585039) (lf 9371909845535072895004) (lf 61027123585039) (lf 61027123585039)) (node (lf 129757137707204) (lf 1071964475467087940) (lf 129757137707204) (lf 129757137707204)) (lf 499957839600140334)) (node (node (lf 981886983952629915) (lf 131954483085370) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482805) (lf 9371954891426951331886) (lf 1482805) (lf 1482805)) (node (lf 15101239449) (lf 1071931485487497224) (lf 15101239449) (lf 15101239449)) (lf 991351)) (node (node (lf 106113677910173) (lf 131951597060120) (lf 106113677910173) (lf 106113677910173)) (node (lf 33539064504365) (lf 1144050660901109880) (lf 33539064504365) (lf 33539064504365)) (node (lf 794705) (lf 8781388857392947822624) (lf 794705) (lf 794705)) (lf 69277286400064))) (node (node (node (lf 10134610055) (lf 107212853870620) (lf 10134610055) (lf 10134610055)) (node (lf 10920724715757726105608) (lf 9371657643955939688476) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 56630687899719) (lf 792723697793630244) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117024664420122824) (lf 1062958370958999622) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 5704687641) (lf 954870334661230632) (lf 5704687641) (lf 5704687641)) (node (lf 16040583343) (lf 7379508364282998194206) (lf 16040583343) (lf 16040583343)) (node (lf 52781994590280) (lf 129750358917200) (lf 52781994590280) (lf 52781994590280)) (lf 9372022478413690945710)) (node (node (lf 6241394717) (lf 1008916280780783688) (lf 6241394717) (lf 6241394717)) (node (lf 93696104730989123072213014) (lf 1080969476167958586) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 7231916388498450808846) (lf 6241869851) (lf 6241869851)) (lf 17114833147)) (node (node (lf 123708011454617) (lf 810742500590780460) (lf 123708011454617) (lf 123708011454617)) (node (lf 2361457992901419434012) (lf 806234502379896840) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 15772475619) (lf 990879885126402080) (lf 15772475619) (lf 15772475619)) (lf 3359023))) (node (node (node (lf 84122371432581) (lf 136352529252472) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879653513) (lf 6641611578635998052380) (lf 11879653513) (lf 11879653513)) (node (lf 1477224663142154308) (lf 98418102337584) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 1941739)) (node (node (lf 10671546515) (lf 131954482970668) (lf 10671546515) (lf 10671546515)) (node (lf 97318524526737) (lf 1135039058768003112) (lf 97318524526737) (lf 97318524526737)) (node (lf 6241820741) (lf 7305604282303086018568) (lf 6241820741) (lf 6241820741)) (lf 2056439)) (node (node (lf 2214846487) (lf 1026938375871692886) (lf 2214846487) (lf 2214846487)) (node (lf 1515577) (lf 9150593972437638709312) (lf 1515577) (lf 1515577)) (node (lf 558499136593887260) (lf 990869989521752078) (lf 558499136593887260) (lf 558499136593887260)) (lf 8389501021)) (node (node (lf 1859747) (lf 131953476108340) (lf 1859747) (lf 1859747)) (node (lf 12953575583) (lf 1071931485487259656) (lf 12953575583) (lf 12953575583)) (node (lf 15369789605) (lf 8117450188125295378468) (lf 15369789605) (lf 15369789605)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 8412526040113757855906) (lf 138554572406908) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691323553) (lf 792718200235491354) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012120989734) (lf 8117459201921619902512) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 113811198828687) (lf 878304192388087836) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686309) (lf 8412580074508629049372) (lf 11879686309) (lf 11879686309)) (node (lf 1794253) (lf 120952453562419) (lf 1794253) (lf 1794253)) (lf 139104127590573)) (node (node (lf 32437673631771) (lf 1026927929504596020) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497320592) (lf 1117024660526923820) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101255893) (lf 882780298319200264) (lf 15101255893) (lf 15101255893)) (lf 7852564533)) (node (node (lf 18144022470681) (lf 136355549569144) (lf 18144022470681) (lf 18144022470681)) (node (lf 9150449853405299277976) (lf 9298167937122211463254) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510272543) (lf 1062934181703024666) (lf 6510272543) (lf 6510272543)) (lf 140204243271870))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 9371810764144247308312) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 882803943993278496) (lf 1613893) (lf 1613893)) (node (lf 16711999689) (lf 120952453726268) (lf 16711999689) (lf 16711999689))) (node (node (lf 188435) (lf 954870333990141982) (lf 188435) (lf 188435)) (node (lf 11879702695) (lf 9371954881531346681884) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 108859637760070) (lf 7449747535) (lf 7449747535)) (lf 132507192090799)) (node (node (lf 2214830107) (lf 900827140743299136) (lf 2214830107) (lf 2214830107)) (node (lf 4094074917) (lf 9297996781644673400884) (lf 4094074917) (lf 4094074917)) (node (lf 16711950537) (lf 693632413309550606) (lf 16711950537) (lf 16711950537)) (lf 2040055)) (node (node (lf 123705863954585) (lf 810733704497758236) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860077) (lf 135800423866400) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555735073) (lf 882793492458733600) (lf 53332555735073) (lf 53332555735073)) (lf 3424519))) (node (node (node (lf 13356032135) (lf 107213927612460) (lf 13356032135) (lf 13356032135)) (node (lf 11342766245) (lf 1080956280014962716) (lf 11342766245) (lf 11342766245)) (node (lf 3763523143490421145606) (lf 1112496871106445348) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 1117024664419893416) (lf 1071977664975962192) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 46182978256914) (lf 131954482937896) (lf 46182978256914) (lf 46182978256914)) (node (lf 8781505959783715618958) (lf 7084360464600666636328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6443114568) (lf 130849870561360) (lf 6443114568) (lf 6443114568)) (lf 16175177905)) (node (node (lf 6241624093) (lf 1117002671837872200) (lf 6241624093) (lf 6241624093)) (node (lf 1515671) (lf 9371954898024021098554) (lf 1515671) (lf 1515671)) (node (lf 6107586587) (lf 8707655914397899292686) (lf 6107586587) (lf 6107586587)) (lf 17114816747)) (node (node (lf 8265006124671624773784) (lf 1008900884195442732) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4575080794194715181084) (lf 882780298319126536) (lf 4575080794194715181084) (lf 4575080794194715181084)) (node (lf 59930162520101) (lf 7231916400593078714404) (lf 59930162520101) (lf 59930162520101)) (lf 3391797))) (node (node (node (lf 110511187435657) (lf 878294296514854936) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550774947) (lf 9297942725255005323292) (lf 12550774947) (lf 12550774947)) (node (lf 13490512069) (lf 891809487940640816) (lf 13490512069) (lf 13490512069)) (lf 1925347)) (node (node (lf 7895918115861830975622) (lf 878304193596047406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783057) (lf 6862999537914772619308) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804051) (lf 7231844327605877866504) (lf 14832804051) (lf 14832804051)) (lf 2056419)) (node (node (lf 2080595983) (lf 1144031966183538774) (lf 2080595983) (lf 2080595983)) (node (lf 8120639541) (lf 1117024661869101120) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 6051252716781923729434) (lf 139103322218709) (lf 139103322218709)) (lf 114852565098911132447113276)) (node (node (lf 55528894275619) (lf 1135009370343440442) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325179) (lf 738668407637180430) (lf 17114325179) (lf 17114325179)) (node (lf 16443613413) (lf 8781541981979301953572) (lf 16443613413) (lf 16443613413)) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 7084252369413516525592) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115624272032) (lf 882803943590625306) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911047) (lf 1062946276331094064) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837191354318991) (lf 1008892084880957468) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 129754184655012) (lf 9371810766343270563868) (lf 129754184655012) (lf 129754184655012)) (node (lf 1925327) (lf 135805658841148) (lf 1925327) (lf 1925327)) (lf 9298240007368015970476)) (node (node (lf 405355854314037266) (lf 1144021519816441908) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 434227) (lf 9372062976718496792620) (lf 434227) (lf 434227)) (node (lf 15101255881) (lf 1071931485487333384) (lf 15101255881) (lf 15101255881)) (lf 16712114357)) (node (node (lf 53330676293663) (lf 1144050657881211000) (lf 53330676293663) (lf 53330676293663)) (node (lf 11585104751532957909018) (lf 1117024664016584800) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 567506335647318094) (lf 891797393983979546) (lf 567506335647318094) (lf 567506335647318094)) (lf 8523817057))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 26940786663461) (lf 9298167903037351002136) (lf 26940786663461) (lf 26940786663461)) (node (lf 54981219098690) (lf 98417028759584) (lf 54981219098690) (lf 54981219098690)) (node (lf 16175112393) (lf 1071986461069115452) (lf 16175112393) (lf 16175112393))) (node (node (lf 10403111059) (lf 131954482855966) (lf 10403111059) (lf 10403111059)) (node (lf 97318524477583) (lf 9298275991627431346204) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302181903) (lf 1071965570347876403) (lf 5302181903) (lf 5302181903)) (lf 140203907735727)) (node (node (lf 4093878299) (lf 1026927930309902400) (lf 4093878299) (lf 4093878299)) (node (lf 134152768102578) (lf 1080969475765305396) (lf 134152768102578) (lf 134152768102578)) (node (lf 1117015867253227720) (lf 8707583856803861233678) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2039929)) (node (node (lf 88521223381137) (lf 131951865495580) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311925) (lf 135804450734131) (lf 68723839311925) (lf 68723839311925)) (node (lf 15101296800) (lf 1062937480237908000) (lf 15101296800) (lf 15101296800)) (lf 3440927))) (node (node (node (lf 40134926082057) (lf 107215269789760) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 6641602571436743295004) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486430125394151096454) (lf 98417297195044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742819)) (node (node (lf 1677910023) (lf 878297596391964716) (lf 1677910023) (lf 1677910023)) (node (lf 35737416622121) (lf 9150449844055423057960) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150867) (lf 5903597689503081414664) (lf 14430150867) (lf 14430150867)) (lf 811091)) (node (node (lf 120957017759898) (lf 1008922877850550356) (lf 120957017759898) (lf 120957017759898)) (node (lf 1466519) (lf 8265042170506912530496) (lf 1466519) (lf 1466519)) (node (lf 14698569883) (lf 1062927584633257998) (lf 14698569883) (lf 14698569883)) (lf 16846119099)) (node (node (lf 1335331) (lf 1144008873016803372) (lf 1335331) (lf 1335331)) (node (lf 4228341807) (lf 1112497968739041288) (lf 4228341807) (lf 4228341807)) (node (lf 64328208785445) (lf 8781442902787499622436) (lf 64328208785445) (lf 64328208785445)) (lf 3522869))) (node (node (node (lf 7379454313395251101828) (lf 878307490654584856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128655344107682) (lf 7379508363183486566428) (lf 128655344107682) (lf 128655344107682)) (node (lf 13490512009) (lf 135801497845808) (lf 13490512009) (lf 13490512009)) (lf 68726792429613)) (node (node (lf 3825475609) (lf 963877534318641198) (lf 3825475609) (lf 3825475609)) (node (lf 97318390276241) (lf 7084387488397454164012) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443482325) (lf 8707583853505326350344) (lf 16443482325) (lf 16443482325)) (lf 1859763)) (node (node (lf 88521357615255) (lf 1117015865977405536) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825541145) (lf 9372062987713613070400) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 7305631313796454940698) (lf 139103322218653) (lf 139103322218653)) (lf 139105000128748)) (node (node (lf 55528894341157) (lf 131954281414720) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 98415820636174) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 882802288551755824) (lf 16443547813) (lf 16443547813)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 9297861658262689251352) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 98416626106394) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 891820483057057852) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 97317584773263) (lf 131954482839580) (lf 97317584773263) (lf 97317584773263)) (node (lf 34637904994319) (lf 9371846795140289593372) (lf 34637904994319) (lf 34637904994319)) (node (lf 1053962173398220994) (lf 107760126132292) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 69826438324327)) (node (node (lf 102815008776339) (lf 963877535123947578) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482931) (lf 9150449847353957941294) (lf 1482931) (lf 1482931)) (node (lf 14430052505) (lf 8707754990291166740488) (lf 14430052505) (lf 14430052505)) (lf 16443547861)) (node (node (lf 432380750814494748) (lf 774702708455473176) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 35738222026805) (lf 9372063005305799114848) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 738678303845810208) (lf 1843297) (lf 1843297)) (lf 8389599297))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 26940786647049) (lf 6198817663272125448220) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 990890335050367008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081609) (lf 1062957271447371844) (lf 16712081609) (lf 16712081609))) (node (node (lf 5704458259) (lf 878296496611885096) (lf 5704458259) (lf 5704458259)) (node (lf 131403519221903) (lf 7895981169550786134046) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714439) (lf 120954265763920) (lf 16040714439) (lf 16040714439)) (lf 9372026984762366017710)) (node (node (lf 270365) (lf 1135014321366990912) (lf 270365) (lf 270365)) (node (lf 466983) (lf 9371846808334429126708) (lf 466983) (lf 466983)) (node (lf 1117015867253129368) (lf 7305649321597894688782) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 2056315)) (node (node (lf 123705863938193) (lf 963857191340261406) (lf 123705863938193) (lf 123705863938193)) (node (lf 33538661785629) (lf 806229004821676040) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181492323) (lf 891800692518862880) (lf 7181492323) (lf 7181492323)) (lf 3408169))) (node (node (node (lf 324281165013917702) (lf 125357412974692) (lf 324281165013917702) (lf 324281165013917702)) (node (lf 12416524453) (lf 7822194192156302082076) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453701) (lf 1062947929356861476) (lf 44535120453701) (lf 44535120453701)) (lf 13355992209000642732130)) (node (node (lf 10268893331) (lf 900827139401121836) (lf 10268893331) (lf 10268893331)) (node (lf 26941122248744) (lf 9150593959243499175976) (lf 26941122248744) (lf 26941122248744)) (node (lf 8043744303020015894674) (lf 8781289765007005958152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056437)) (node (node (lf 18144022454295) (lf 1117009268907638868) (lf 18144022454295) (lf 18144022454295)) (node (lf 1368215) (lf 9298113881832055013440) (lf 1368215) (lf 1368215)) (node (lf 68725987057693) (lf 891790796914212878) (lf 68725987057693) (lf 68725987057693)) (lf 68727732019293)) (node (node (lf 11208532131) (lf 864790094165835828) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 135798813491208) (lf 8523341871) (lf 8523341871)) (node (lf 13134604253569890156580) (lf 1062939679261163556) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473719))) (node (node (node (lf 1171471) (lf 1026927927625547800) (lf 1171471) (lf 1171471)) (node (lf 3288703013) (lf 9371756723147742019612) (lf 3288703013) (lf 3288703013)) (node (lf 1646729) (lf 107764152565820) (lf 1646729) (lf 1646729)) (lf 558506284292014124)) (node (node (lf 10805780631) (lf 131954482987054) (lf 10805780631) (lf 10805780631)) (node (lf 132503030833297) (lf 1080969475228434476) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 7305649318299359805448) (lf 1761367) (lf 1761367)) (lf 8389599349)) (node (node (lf 105014166282383) (lf 131956697751652) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416622761) (lf 1080987069293789256) (lf 12416622761) (lf 12416622761)) (node (lf 8265136760400524181660) (lf 8781370839695903424538) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 2089087)) (node (node (lf 450388552992464930) (lf 1144024266179592264) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 35738222010417) (lf 98415820800014) (lf 35738222010417) (lf 35738222010417)) (node (lf 130307497435301) (lf 1062946276330930224) (lf 130307497435301) (lf 130307497435301)) (lf 3391829))))) (node (node (node (node (node (lf 286727) (lf 3473751) (lf 286727) (lf 286727)) (node (lf 125905424130181) (lf 1135030261064368224) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362543137) (lf 806232304564568090) (lf 4362543137) (lf 4362543137)) (node (lf 61029808136231) (lf 8707746005082144538672) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 113810124972175) (lf 878288799225069596) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094009381) (lf 7822284264148849655836) (lf 4094009381) (lf 4094009381)) (node (lf 58280156708930) (lf 12013142076) (lf 58280156708930) (lf 58280156708930)) (lf 132507057823917)) (node (node (lf 12416393353) (lf 900827139937992756) (lf 12416393353) (lf 12416393353)) (node (lf 7084346957107568115856) (lf 8265105209906579554348) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430134423) (lf 7305703361494888349704) (lf 14430134423) (lf 14430134423)) (lf 8389566549)) (node (node (lf 855771900802187406) (lf 1117019164512288870) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 16711688377) (lf 9372081006510169096264) (lf 16711688377) (lf 16711688377)) (node (lf 8523620443) (lf 891797393312808986) (lf 8523620443) (lf 8523620443)) (lf 140204511772910))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (node (lf 15503532199) (lf 7822284261949826400280) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 87964957171744) (lf 1630403) (lf 1630403)) (node (lf 16712081639) (lf 108857020432444) (lf 16712081639) (lf 16712081639))) (node (node (lf 792721505079378056) (lf 878294296917508126) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11142112670088899641358) (lf 1080987066340999196) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 1112519962998456388) (lf 1695823) (lf 1695823)) (lf 567514583058202670)) (node (node (lf 981886983818403986) (lf 1116999922454822970) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538930286629) (lf 1117024660661141550) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711852233) (lf 8707854069482969071624) (lf 16711852233) (lf 16711852233)) (lf 1040503)) (node (node (lf 123705863954589) (lf 711654512695427100) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064504349) (lf 1144052859924365436) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510223393) (lf 792721499374354464) (lf 6510223393) (lf 6510223393)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 107212988088350) (lf 11208351879) (lf 11208351879)) (node (lf 10920724719606218145800) (lf 7084306414808068325404) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 3763523143490488295490) (lf 90163980427300) (lf 3763523143490488295490) (lf 3763523143490488295490)) (node (lf 1117024664420122792) (lf 1071965570347958342) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 5704687645) (lf 963877533915988008) (lf 5704687645) (lf 5704687645)) (node (lf 16040452239) (lf 9371846796239801221150) (lf 16040452239) (lf 16040452239)) (node (lf 52781994590280) (lf 135805524607056) (lf 52781994590280) (lf 52781994590280)) (lf 16175194349)) (node (node (lf 51131384602653) (lf 1026930679290298440) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515699) (lf 9150449853951027707962) (lf 1515699) (lf 1515699)) (node (lf 745555) (lf 7305703364793423233038) (lf 745555) (lf 745555)) (lf 16980599019)) (node (node (lf 123708011454609) (lf 864785696119324716) (lf 123708011454609) (lf 123708011454609)) (node (lf 4575080794195117899820) (lf 792708304630841352) (lf 4575080794195117899820) (lf 4575080794195117899820)) (node (lf 8634112179769926238370) (lf 1062937480238071840) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408175))) (node (node (node (lf 92918464454789) (lf 138551552508028) (lf 92918464454789) (lf 92918464454789)) (node (lf 12416524425) (lf 7379481341585722294300) (lf 12416524425) (lf 12416524425)) (node (lf 12101424440460528091144) (lf 135801497681968) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16040943843)) (node (node (lf 14429642899) (lf 1116999921515298860) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849709) (lf 9298275998224501112872) (lf 132503030849709) (lf 132503030849709)) (node (lf 7852499029) (lf 693629114774667272) (lf 7852499029) (lf 7852499029)) (lf 2023651)) (node (node (lf 2214846479) (lf 131955758227542) (lf 2214846479) (lf 2214846479)) (node (lf 4362543157) (lf 9298167925027583557696) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 1062927584633421838) (lf 121510733455517) (lf 121510733455517)) (lf 8389500989)) (node (node (lf 1351717) (lf 1135006071808557108) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 1071955126732570632) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681093) (lf 8781532974780047196196) (lf 130307497681093) (lf 130307497681093)) (lf 3440955)))) (node (node (node (node (lf 36286165565446) (lf 3375461) (lf 36286165565446) (lf 36286165565446)) (node (lf 8412490009117514285188) (lf 139654084034686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288670369) (lf 84666422288410) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911075) (lf 8707755012281399296048) (lf 16040911075) (lf 16040911075))) (node (node (lf 783713206245908614) (lf 878307490923020316) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15906250925) (lf 1080969474154692636) (lf 15906250925) (lf 15906250925)) (node (lf 1925325) (lf 129754385449020) (lf 1925325) (lf 1925325)) (lf 9298240007368016167116)) (node (node (lf 405340461017030674) (lf 131954483036212) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 8855301943827497287824) (lf 1135039059036438572) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430150857) (lf 891787497708158984) (lf 14430150857) (lf 14430150857)) (lf 16980582645)) (node (node (lf 35736342749213) (lf 138554572824700) (lf 35736342749213) (lf 35736342749213)) (node (lf 1531963) (lf 9150621006130030886998) (lf 1531963) (lf 1531963)) (node (lf 8523620383) (lf 1071941381091983386) (lf 8523620383) (lf 8523620383)) (lf 8523849849))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 15503515783) (lf 9371846792941266337816) (lf 15503515783) (lf 15503515783)) (node (lf 55531042054213) (lf 891800691847618592) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999657) (lf 129749620490300) (lf 16711999657) (lf 16711999657))) (node (node (lf 221203) (lf 963877533244899358) (lf 221203) (lf 221203)) (node (lf 12819243183) (lf 1117024659453181980) (lf 12819243183) (lf 12819243183)) (node (lf 5436465167) (lf 135802974240838) (lf 5436465167) (lf 5436465167)) (lf 140203907735783)) (node (node (lf 2214830107) (lf 954870336271843392) (lf 2214830107) (lf 2214830107)) (node (lf 93091568025198314593337380) (lf 7379562419573154644020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101141145) (lf 6051252710184853962766) (lf 15101141145) (lf 15101141145)) (lf 2089207)) (node (node (lf 106113677910161) (lf 864776900026302492) (lf 106113677910161) (lf 106113677910161)) (node (lf 68723570860061) (lf 16576380979) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321697) (lf 891800691847692320) (lf 6510321697) (lf 6510321697)) (lf 3375385))) (node (node (node (lf 7305658333200028598407) (lf 107214061830190) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 9150341751067296202780) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023060679) (lf 891802890870874148) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664285675688) (lf 1071986461069115472) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 46182978256920) (lf 1116999921246863400) (lf 46182978256920) (lf 46182978256920)) (node (lf 1450033) (lf 7084387486198430908456) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 135805658841168) (lf 5839167571) (lf 5839167571)) (lf 132507124990128)) (node (node (lf 6241624093) (lf 1135017070347386952) (lf 6241624093) (lf 6241624093)) (node (lf 2023609) (lf 1117024661466447930) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 8781442890692871716878) (lf 14832853203) (lf 14832853203)) (lf 17114816731)) (node (node (lf 8265006124671624773776) (lf 1026915282704957484) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4362592315) (lf 882803942382665736) (lf 4362592315) (lf 4362592315)) (node (lf 55531981545509) (lf 7305703376888051138596) (lf 55531981545509) (lf 55531981545509)) (lf 3424565))) (node (node (node (lf 110512261177481) (lf 878296495538143256) (lf 110512261177481) (lf 110512261177481)) (node (lf 102266259734690) (lf 9371729701549977747484) (lf 102266259734690) (lf 102266259734690)) (node (lf 110514274869385) (lf 96762392371248) (lf 110514274869385) (lf 110514274869385)) (lf 2056427)) (node (node (lf 1253401) (lf 878307492130979886) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 7084360466799689891884) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916741) (lf 7305631303900850290696) (lf 14295916741) (lf 14295916741)) (lf 2056403)) (node (node (lf 4228112411) (lf 1026943873429831776) (lf 4228112411) (lf 4228112411)) (node (lf 4362543145) (lf 1135039060378615872) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 6493974574551758274586) (lf 123709890928797) (lf 123709890928797)) (lf 139105067180253)) (node (node (lf 29140078370853) (lf 900825488254632000) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 806234502782550030) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 990882084149657636) (lf 15906676933) (lf 15906676933)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 7379400274593406222360) (lf 1368103) (lf 1368103)) (node (lf 106115624206496) (lf 891797393312735258) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911015) (lf 1071953475720052784) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837191354310790) (lf 1008913529384468508) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1433647) (lf 8265042150715703230492) (lf 1433647) (lf 1433647)) (node (lf 1794243) (lf 891820490371940420) (lf 1794243) (lf 1794243)) (lf 9298226494919463764140)) (node (node (lf 102815008792731) (lf 878307492936286266) (lf 102815008792731) (lf 102815008792731)) (node (lf 483379) (lf 9372080991117006307372) (lf 483379) (lf 483379)) (node (lf 16711950551) (lf 882780299124572168) (lf 16711950551) (lf 16711950551)) (lf 16980549861)) (node (node (lf 53330676293657) (lf 1144052856904466556) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325083) (lf 1135039062526099552) (lf 12819325083) (lf 12819325083)) (node (lf 432395048022818846) (lf 990876586591518746) (lf 432395048022818846) (lf 432395048022818846)) (lf 8523817025))) (node (node (node (lf 2617368583) (lf 3473785) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 9371954879332323426328) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 87968916832288) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175112361) (lf 891820483728162884) (lf 16175112361) (lf 16175112361))) (node (node (lf 14161240211) (lf 1116999920575774750) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221927) (lf 9372062967922403770396) (lf 131403519221927) (lf 131403519221927)) (node (lf 909391) (lf 1071965574978715718) (lf 909391) (lf 909391)) (lf 132507191861423)) (node (node (lf 6241361947) (lf 1035935129564659776) (lf 6241361947) (lf 6241361947)) (node (lf 1098979476296319140) (lf 9298023803242437673012) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008923978503880856) (lf 8781370833098833657870) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1693419988264583224)) (node (node (lf 106113677893785) (lf 1134992877669023772) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221912093) (lf 639585917299965960) (lf 35738221912093) (lf 35738221912093)) (node (lf 6913040483) (lf 1071944679626866720) (lf 6913040483) (lf 6913040483)) (lf 3391779))) (node (node (node (lf 21991843241990) (lf 109964250185800) (lf 21991843241990) (lf 21991843241990)) (node (lf 97318121808009) (lf 6862963500321660567580) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466154191170060422) (lf 90167940087844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8255283307)) (node (node (lf 5838675991) (lf 878300894926897196) (lf 5838675991) (lf 5838675991)) (node (lf 35737416605737) (lf 9298023796645367906344) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 639585917903945736) (lf 14295916691) (lf 14295916691)) (lf 811059)) (node (node (lf 14765236378) (lf 1026937276360065108) (lf 14765236378) (lf 14765236378)) (node (lf 1564839) (lf 1080973874617188416) (lf 1564839) (lf 1564839)) (node (lf 16846119067) (lf 1071934784022216718) (lf 16846119067) (lf 16846119067)) (lf 9372081034554964132026)) (node (node (lf 2617548835) (lf 954858788178526254) (lf 2617548835) (lf 2617548835)) (node (lf 4228341791) (lf 74772159815688) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418382426180) (lf 882795691481989156) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359031))) (node (node (node (lf 7379454317793297612932) (lf 900827138058944536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344124066) (lf 8264952078723155656732) (lf 128655344124066) (lf 128655344124066)) (node (lf 1646789) (lf 990888681219186736) (lf 1646789) (lf 1646789)) (lf 68177036656740)) (node (node (lf 3825410057) (lf 1008913530592428078) (lf 3825410057) (lf 3825410057)) (node (lf 132503030833321) (lf 9297996777246626889772) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443416773) (lf 8781370829800298774536) (lf 16443416773) (lf 16443416773)) (lf 1728691)) (node (node (lf 88521357615247) (lf 1135030264486920288) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639529) (lf 9372081002112122585152) (lf 8120639529) (lf 8120639529)) (node (lf 121510330736797) (lf 720660608143589402) (lf 121510330736797) (lf 121510330736797)) (lf 139105000128732)) (node (node (lf 234211372563734562) (lf 1135012668878323776) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 35738356260913) (lf 882803942785318926) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369543845) (lf 891809487940714544) (lf 15369543845) (lf 15369543845)) (lf 3457353)))) (node (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (node (lf 3154436131) (lf 9371648634557661675544) (lf 3154436131) (lf 3154436131)) (node (lf 581699) (lf 135800021450778) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 107757508788284) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 97317584773257) (lf 1116999920441557020) (lf 97317584773257) (lf 97317584773257)) (node (lf 61027123601455) (lf 9298113862040845713436) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832738501) (lf 135802840023108) (lf 14832738501) (lf 14832738501)) (lf 69826438324271)) (node (node (lf 120409073901723) (lf 1008913531397734458) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532083) (lf 9298023799943902789678) (lf 1532083) (lf 1532083)) (node (lf 16711868569) (lf 8781541966586139164680) (lf 16711868569) (lf 16711868569)) (lf 16443547829)) (node (node (lf 432380750814478360) (lf 864774701003046936) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 35738222026797) (lf 9372081019704308629600) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321745) (lf 7231862355198526914592) (lf 6510321745) (lf 6510321745)) (lf 8389402689))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 7084261378811794538524) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 1062947929088426016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081577) (lf 1071964470836330564) (lf 16712081577) (lf 16712081577))) (node (node (lf 5704687635) (lf 878300894658461736) (lf 5704687635) (lf 5704687635)) (node (lf 11745419407) (lf 8264916051025648255006) (lf 11745419407) (lf 11745419407)) (node (lf 13893165199) (lf 135804450734160) (lf 13893165199) (lf 13893165199)) (lf 8855513644349823500462)) (node (node (lf 4093911069) (lf 1144021520621748288) (lf 4093911069) (lf 4093911069)) (node (lf 516147) (lf 9371954894725486215220) (lf 516147) (lf 516147)) (node (lf 1117015867118911640) (lf 738668409583337486) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 8389615723)) (node (node (lf 123708011454621) (lf 1008893187614048286) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570810925) (lf 720650710592782344) (lf 68723570810925) (lf 68723570810925)) (node (lf 3911169165770642440226) (lf 8117459193125526880288) (lf 3911169165770642440226) (lf 3911169165770642440226)) (lf 3424553))) (node (node (node (lf 39585103151113) (lf 126456924602470) (lf 39585103151113) (lf 39585103151113)) (node (lf 11342749833) (lf 1080958479038251036) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 1071946878650048548) (lf 40136939708425) (lf 40136939708425)) (lf 16040960235)) (node (node (lf 10671562903) (lf 954870334929666092) (lf 10671562903) (lf 10671562903)) (node (lf 35187660800044) (lf 9298167911833444024360) (lf 35187660800044) (lf 35187660800044)) (node (lf 1744981) (lf 5903651732698609958920) (lf 1744981) (lf 1744981)) (lf 2007267)) (node (node (lf 18144022454287) (lf 1135023667417153620) (lf 18144022454287) (lf 18144022454287)) (node (lf 2023591) (lf 9371900858127027437632) (lf 2023591) (lf 2023591)) (node (lf 432396697558745116) (lf 8117459183229922230286) (lf 432396697558745116) (lf 432396697558745116)) (lf 68727732019261)) (node (node (lf 1351843) (lf 900818891184865332) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 990866690986631176) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418382180388) (lf 1071946878650122276) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3506487))) (node (node (node (lf 42882966872070) (lf 131954482806808) (lf 42882966872070) (lf 42882966872070)) (node (lf 59926672416805) (lf 7084387479601361141788) (lf 59926672416805) (lf 59926672416805)) (node (lf 745551) (lf 107760126033980) (lf 745551) (lf 745551)) (lf 68177036607532)) (node (node (lf 10268893321) (lf 1116999921649516590) (lf 10268893321) (lf 10268893321)) (node (lf 106114751733905) (lf 9150449846254446313516) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839151175) (lf 738665111048454152) (lf 5839151175) (lf 5839151175)) (lf 8121131109)) (node (node (lf 87421577519247) (lf 1117018065000661092) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416622745) (lf 9298167929425630068808) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344028) (lf 738675006653104154) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1040495)) (node (node (lf 450388552992489509) (lf 1008922874427998292) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 35738221944865) (lf 78073312182286) (lf 35738221944865) (lf 35738221944865)) (node (lf 134705543946405) (lf 1071953475719888944) (lf 134705543946405) (lf 134705543946405)) (lf 3490133))))) (node (node (node (node (node (lf 548871) (lf 3490135) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 1144037460319125600) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362477601) (lf 1112477079225761818) (lf 4362477601) (lf 4362477601)) (node (lf 13208400242012121219110) (lf 8781532981377116962864) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 113811198713999) (lf 878294296783290396) (lf 113811198713999) (lf 113811198713999)) (node (lf 7315234853) (lf 7896071240443822080028) (lf 7315234853) (lf 7315234853)) (node (lf 1695949) (lf 7986610236) (lf 1695949) (lf 1695949)) (lf 139104396091565)) (node (node (lf 828750302635278472) (lf 954870335466537012) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497320616) (lf 9371909854331165917228) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430036119) (lf 792708306576998408) (lf 14430036119) (lf 14430036119)) (lf 8389566517)) (node (node (lf 855771900802154638) (lf 1135033563021803622) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12416524441) (lf 1135039061720793172) (lf 12416524441) (lf 12416524441)) (node (lf 6510305311) (lf 84667764539418) (lf 6510305311) (lf 6510305311)) (lf 1148555360443678910))) (node (node (node (lf 13221568645) (lf 3473779) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 8265006119719660945432) (lf 15503515811) (lf 15503515811)) (node (lf 1728707) (lf 98417028595744) (lf 1728707) (lf 1728707)) (node (lf 16175128777) (lf 990900775847247932) (lf 16175128777) (lf 16175128777))) (node (node (lf 96767761850504) (lf 878300893987373086) (lf 96767761850504) (lf 96767761850504)) (node (lf 11142328850567662002214) (lf 9150593952646429409308) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436465223) (lf 108857020432435) (lf 5436465223) (lf 5436465223)) (lf 567514582789767214)) (node (node (lf 981886983952621714) (lf 1135014320964337722) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094107701) (lf 1135039059170656302) (lf 4094107701) (lf 4094107701)) (node (lf 14295834777) (lf 5903651735997144842254) (lf 14295834777) (lf 14295834777)) (lf 974951)) (node (node (lf 88521357598865) (lf 774704907478728732) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570860085) (lf 9372081032898448162936) (lf 68723570860085) (lf 68723570860085)) (node (lf 794657) (lf 7231916398394055458848) (lf 794657) (lf 794657)) (lf 3358983))) (node (node (node (lf 13355835527) (lf 107213659177000) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824421) (lf 7379454319987958022172) (lf 97318121824421) (lf 97318121824421)) (node (lf 3173191301036161646598) (lf 98417297031204) (lf 3173191301036161646598) (lf 3173191301036161646598)) (node (lf 1080990369708572840) (lf 8707854103567829532742) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 28589181566994) (lf 1008913530189774888) (lf 28589181566994) (lf 28589181566994)) (node (lf 131403384938639) (lf 9371954882630858309662) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436457032) (lf 130849266335795) (lf 5436457032) (lf 5436457032)) (lf 132507192107185)) (node (node (lf 499741) (lf 1035937878545055816) (lf 499741) (lf 499741)) (node (lf 1564857) (lf 9298023806540972556346) (lf 1564857) (lf 1564857)) (node (lf 1007707) (lf 792711605111881742) (lf 1007707) (lf 1007707)) (lf 16980599003)) (node (node (lf 7084274890716363292816) (lf 900814493138354220) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4575080794195117834268) (lf 806241099449761800) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 1876069) (lf 1071944679627030560) (lf 1876069) (lf 1876069)) (lf 3440943))) (node (node (node (lf 110510650499205) (lf 139651064135806) (lf 110510650499205) (lf 110510650499205)) (node (lf 6789194545579406164104) (lf 1080959578549895196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1477224663142154248) (lf 882803945067020336) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16846282987)) (node (node (lf 14429708439) (lf 1135014320024813612) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783081) (lf 9372062974519473537064) (lf 106114751783081) (lf 106114751783081)) (node (lf 7852433477) (lf 6051252706886319079432) (lf 7852433477) (lf 7852433477)) (lf 2023635)) (node (node (lf 4228128799) (lf 1117010368419266646) (lf 4228128799) (lf 4228128799)) (node (lf 3825639465) (lf 9371954901322555981888) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 1071934784022380558) (lf 139103053766813) (lf 139103053766813)) (lf 8389369917)) (node (node (lf 29139809902627) (lf 864793392700719162) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819325103) (lf 693632411363393550) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681061) (lf 891802891542118436) (lf 130307497681061) (lf 130307497681061)) (lf 3473723)))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 1144050654458658936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869299194036617376) (lf 98416625942554) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007367) (lf 8781541988576371720240) (lf 15504007367) (lf 15504007367))) (node (node (lf 927828394321764486) (lf 900827138327379996) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 15906218149) (lf 9150449837458353291292) (lf 15906218149) (lf 15906218149)) (node (lf 1695939) (lf 135805524607036) (lf 1695939) (lf 1695939)) (lf 9298240007368016167084)) (node (node (lf 405355854314045467) (lf 1116999922052169780) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 8855301943827363070096) (lf 1144046258291195948) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711868629) (lf 74772159889416) (lf 16711868629) (lf 16711868629)) (lf 16712114405)) (node (node (lf 35736342749209) (lf 139654084452478) (lf 35736342749209) (lf 35736342749209)) (node (lf 11585104751533025091634) (lf 1144046261109768278) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8523571231) (lf 882790194729222170) (lf 8523571231) (lf 8523571231)) (lf 8523849825))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 1080981568514342936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46184320770114) (lf 891811143248035872) (lf 46184320770114) (lf 46184320770114)) (node (lf 15503794345) (lf 130849266335804) (lf 15503794345) (lf 15503794345))) (node (node (lf 679955) (lf 1008913529518686238) (lf 679955) (lf 679955)) (node (lf 11879702671) (lf 1135039057962696732) (lf 11879702671) (lf 11879702671)) (node (lf 647239) (lf 990900775847247923) (lf 647239) (lf 647239)) (lf 132507192058031)) (node (node (lf 33537319477275) (lf 963877535526600768) (lf 33537319477275) (lf 33537319477275)) (node (lf 134702591025317) (lf 7822284277342989189172) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950489) (lf 7305631307199385174030) (lf 16711950489) (lf 16711950489)) (lf 2023655)) (node (node (lf 123705863954577) (lf 900805697045331996) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738221977645) (lf 16576544819) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510223393) (lf 87966299422752) (lf 6510223393) (lf 6510223393)) (lf 3408153))) (node (node (node (lf 1122313) (lf 107214464483380) (lf 1122313) (lf 1122313)) (node (lf 11879653543) (lf 9297915703657241051164) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093634) (lf 891811143516471332) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1925227)) (node (node (lf 1237015) (lf 1135014319756378152) (lf 1237015) (lf 1237015)) (node (lf 26941189365801) (lf 8265006128515753967656) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 1071977669606621276) (lf 6107603027) (lf 6107603027)) (lf 1007733)) (node (node (lf 121506840682651) (lf 1144024269602144328) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564851) (lf 1135039059975962682) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 882783596854083598) (lf 16846135515) (lf 16846135515)) (lf 17114816699)) (node (node (lf 8265006124671624741008) (lf 131952939237420) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4362592303) (lf 891787497708085256) (lf 4362592303) (lf 4362592303)) (node (lf 64328745918533) (lf 792723699739787300) (lf 64328745918533) (lf 64328745918533)) (lf 3473717))) (node (node (node (lf 6198790635083801870468) (lf 878297595049787416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128654538801314) (lf 6862999529118679597084) (lf 128654538801314) (lf 128654538801314)) (node (lf 1646791) (lf 98418102501424) (lf 1646791) (lf 1646791)) (lf 1941613)) (node (node (lf 1677910025) (lf 900827139535339566) (lf 1677910025) (lf 1677910025)) (node (lf 132503030849681) (lf 9297969755648862617644) (lf 132503030849681) (lf 132503030849681)) (node (lf 121510330785989) (lf 720650712538939400) (lf 121510330785989) (lf 121510330785989)) (lf 2056371)) (node (node (lf 2080563215) (lf 1035951072684589152) (lf 2080563215) (lf 2080563215)) (node (lf 4362543129) (lf 1144046259633373248) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218701) (lf 720660606801412122) (lf 139103322218701) (lf 139103322218701)) (lf 139104664527069)) (node (node (lf 55528357437477) (lf 1008911879311720512) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325167) (lf 806241099852414990) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 1062939679261327396) (lf 15906676901) (lf 15906676901)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 2751782947) (lf 8264843990133075312664) (lf 2751782947) (lf 2751782947)) (node (lf 869299194036617376) (lf 891811142845382682) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15503777959) (lf 8707854091473201627184) (lf 15503777959) (lf 15503777959))) (node (node (lf 88520417992841) (lf 1026906483658874908) (lf 88520417992841) (lf 88520417992841)) (node (lf 26941189316623) (lf 1080973872201269276) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925315) (lf 1112497972765573188) (lf 1925315) (lf 1925315)) (lf 9298240007367613317292)) (node (node (lf 102814874558611) (lf 900827140340645946) (lf 102814874558611) (lf 102814874558611)) (node (lf 417827) (lf 9150422825756193669166) (lf 417827) (lf 417827)) (node (lf 15101255833) (lf 891787498379329544) (lf 15101255833) (lf 15101255833)) (lf 16980549845)) (node (node (lf 288248520107065368) (lf 702645114417414168) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 16845856923) (lf 1144046261780856928) (lf 16845856923) (lf 16845856923)) (node (lf 567506335647252510) (lf 1062934181703188506) (lf 567506335647252510) (lf 567506335647252510)) (lf 8523620417))) (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663433) (lf 1144046256949018648) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 135800424103968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711983305) (lf 8117459212916736180292) (lf 16711983305) (lf 16711983305))) (node (node (lf 945853788618670227) (lf 1135014319085289502) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015240155279) (lf 9372080982320913285148) (lf 105015240155279) (lf 105015240155279)) (node (lf 647183) (lf 120952453726259) (lf 647183) (lf 647183)) (lf 140203773452463)) (node (node (lf 4093878299) (lf 131954483134528) (lf 4093878299) (lf 4093878299)) (node (lf 134152566751396) (lf 9371810779537410097204) (lf 134152566751396) (lf 134152566751396)) (node (lf 1117015867253227672) (lf 6493992582353198022670) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2040053)) (node (node (lf 123705863938201) (lf 1144000076923781148) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311917) (lf 806222407751811080) (lf 68723839311917) (lf 68723839311917)) (node (lf 7181475939) (lf 882793493264105504) (lf 7181475939) (lf 7181475939)) (lf 3457315))) (node (node (node (lf 39584029286406) (lf 116561319952468) (lf 39584029286406) (lf 39584029286406)) (node (lf 11879653541) (lf 7084324429206577840156) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 135800692539428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449960547)) (node (node (lf 2080563219) (lf 878304193461829676) (lf 2080563219) (lf 2080563219)) (node (lf 288257317273960488) (lf 9371810772940340330536) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 14698602707) (lf 7305550239107557474312) (lf 14698602707) (lf 14698602707)) (lf 111830139851395718072385586)) (node (node (lf 14765260957) (lf 1035944475614822484) (lf 14765260957) (lf 14765260957)) (node (lf 1564823) (lf 9298059838636526469184) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 7305793436785970806798) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 6644080675) (lf 131953073455150) (lf 6644080675) (lf 6644080675)) (node (lf 8523341883) (lf 98415418146824) (lf 8523341883) (lf 8523341883)) (node (lf 13134604257418382426148) (lf 891802890870947876) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408183))) (node (node (node (lf 7379454317793767399558) (lf 954870333587488792) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 1080962877084827676) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 1112519961656279088) (lf 13490495625) (lf 13490495625)) (lf 59930498072620)) (node (node (lf 10330428900450345598984) (lf 1026927929101942830) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766673) (lf 9371783753541599313964) (lf 106114751766673) (lf 106114751766673)) (node (lf 134705007206597) (lf 738665109706276872) (lf 134705007206597) (lf 134705007206597)) (lf 9224480056518695862450)) (node (node (lf 105014166282395) (lf 1144037463741677664) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639513) (lf 9371900862525073948744) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 8117288053041151606810) (lf 139103053717661) (lf 139103053717661)) (lf 139105000063196)) (node (node (lf 450384154677518370) (lf 1144019868133081152) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 4362592305) (lf 891811142040076302) (lf 4362592305) (lf 4362592305)) (node (lf 134706081079493) (lf 96762392444976) (lf 134706081079493) (lf 134706081079493)) (lf 3539273)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 6346391613663047041048) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 738678303241830432) (lf 680003) (lf 680003)) (node (lf 16175128805) (lf 990899676335603772) (lf 16175128805) (lf 16175128805))) (node (node (lf 87970662170760) (lf 1135014318951071772) (lf 87970662170760) (lf 87970662170760)) (node (lf 61026184060943) (lf 8265105201110486532124) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480325) (lf 990899682174271556) (lf 15906480325) (lf 15906480325)) (lf 69826438291503)) (node (node (lf 837756402579759250) (lf 1026927929907249210) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466531) (lf 1080987067548958766) (lf 1466531) (lf 1466531)) (node (lf 15101239497) (lf 990866690986868744) (lf 15101239497) (lf 15101239497)) (lf 16443416757)) (node (node (lf 88521357631641) (lf 900803498022076440) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222026781) (lf 1144046262183510118) (lf 35738222026781) (lf 35738222026781)) (node (lf 794717) (lf 7305649331493499338784) (lf 794717) (lf 794717)) (lf 8120967233))) (node (node (node (lf 11208302727) (lf 107212585435160) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 7895918118056491204636) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 1071944679626792992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16174882985) (lf 8707854102468317904964) (lf 16174882985) (lf 16174882985))) (node (node (lf 3557007385) (lf 878307491728326696) (lf 3557007385) (lf 3557007385)) (node (lf 16040452263) (lf 8412490003615593103390) (lf 16040452263) (lf 16040452263)) (node (lf 16040714383) (lf 129749620490291) (lf 16040714383) (lf 16040714383)) (lf 9372026984762365821102)) (node (node (lf 6241394717) (lf 954873085252239432) (lf 6241394717) (lf 6241394717)) (node (lf 417831) (lf 1144046258828066868) (lf 417831) (lf 417831)) (node (lf 1794139) (lf 8781388847497343172622) (lf 1794139) (lf 1794139)) (lf 8389615707)) (node (node (lf 106113677861009) (lf 1144001176435408926) (lf 106113677861009) (lf 106113677861009)) (node (lf 68723570810909) (lf 806232303356608520) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 8707755003485306273824) (lf 15504023779) (lf 15504023779)) (lf 3457321))) (node (node (node (lf 84122371432583) (lf 16107307075) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716705222793) (lf 9297933718055750565916) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453641) (lf 1071955128611618852) (lf 44535120453641) (lf 44535120453641)) (lf 15906726115)) (node (node (lf 10268893319) (lf 1008913530458210348) (lf 10268893319) (lf 10268893319)) (node (lf 35187660783656) (lf 9371954888128416448552) (lf 35187660783656) (lf 35187660783656)) (node (lf 6241820755) (lf 693629113432489992) (lf 6241820755) (lf 6241820755)) (lf 2007251)) (node (node (lf 2214846491) (lf 1144030866671910996) (lf 2214846491) (lf 2214846491)) (node (lf 2023575) (lf 1080981571198697536) (lf 2023575) (lf 2023575)) (node (lf 558499136593936412) (lf 8707754993589701623822) (lf 558499136593936412) (lf 558499136593936412)) (lf 8389566573)) (node (node (lf 15235063971) (lf 1026919680751468596) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 990890333439754248) (lf 12953575611) (lf 12953575611)) (node (lf 15906676963) (lf 7305793448880598712356) (lf 15906676963) (lf 15906676963)) (lf 3522871))) (node (node (node (lf 42884040613894) (lf 1116999920173121560) (lf 42884040613894) (lf 42884040613894)) (node (lf 4094042157) (lf 8264979100320919928860) (lf 4094042157) (lf 4094042157)) (node (lf 876623) (lf 135802839924796) (lf 876623) (lf 876623)) (lf 139104396091627)) (node (node (lf 101715631349897) (lf 1135014320159031342) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607913) (lf 9298023798844391161900) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839052823) (lf 8781388844198808289288) (lf 5839052823) (lf 5839052823)) (lf 8121131093)) (node (node (lf 105014032031887) (lf 1135032463510175844) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711622837) (lf 9371954905720602493000) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811278492) (lf 792718200839471130) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8523735103)) (node (node (lf 125905424130211) (lf 1008923973939626070) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362575921) (lf 135799216144398) (lf 4362575921) (lf 4362575921)) (node (lf 9003074083391570215076) (lf 7305793455477668479024) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539285))))) (node (node (node (node (node (lf 286739) (lf 3539287) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 136355549151352) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96716463925156082222497824) (lf 738675004706947098) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13208400238163494748198) (lf 891809488611885104) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 96217938911367) (lf 878300893853155356) (lf 96217938911367) (lf 96217938911367)) (node (lf 7315365933) (lf 8265006121918684200988) (lf 7315365933) (lf 7315365933)) (node (lf 1679555) (lf 16576544828) (lf 1679555) (lf 1679555)) (lf 132507057627309)) (node (node (lf 1269787) (lf 1008913530995081268) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 9371954890327439704108) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108003719927611542) (lf 8781442887394336833544) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 7852564565)) (node (node (lf 1318945) (lf 1144040762276560998) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 1144046260975550548) (lf 16711622809) (lf 16711622809)) (node (lf 8523620439) (lf 990876586591354906) (lf 8523620439) (lf 8523620439)) (lf 140204511772862))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (node (lf 11745419399) (lf 9298023787849274884120) (lf 11745419399) (lf 11745419399)) (node (lf 1859779) (lf 135800423940128) (lf 1859779) (lf 1859779)) (node (lf 16175128745) (lf 1062958370958917692) (lf 16175128745) (lf 16175128745))) (node (node (lf 1204243) (lf 878307491057238046) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122137102) (lf 9298167905236374257692) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 663631) (lf 108863664291910) (lf 663631) (lf 663631)) (lf 4649079464414407147566)) (node (node (lf 1286173) (lf 1144021520219095098) (lf 1286173) (lf 1286173)) (node (lf 3825639461) (lf 7084387492795500675124) (lf 3825639461) (lf 3825639461)) (node (lf 16711852185) (lf 693632411967373326) (lf 16711852185) (lf 16711852185)) (lf 974935)) (node (node (lf 106113677910169) (lf 783712106733486108) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064438813) (lf 135798813253640) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321745) (lf 792721500716531744) (lf 6510321745) (lf 6510321745)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 94567664214060) (lf 13355901063) (lf 13355901063)) (node (lf 92919941079177) (lf 8264898035527627112476) (lf 92919941079177) (lf 92919941079177)) (node (lf 3763487111394867298310) (lf 882803944261713956) (lf 3763487111394867298310) (lf 3763487111394867298310)) (node (lf 1117019166727536808) (lf 1062970465587003472) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 46181367611410) (lf 1026927928699289640) (lf 46181367611410) (lf 46181367611410)) (node (lf 131404458745999) (lf 1144046257351671838) (lf 131404458745999) (lf 131404458745999)) (node (lf 6443114574) (lf 130853897093200) (lf 6443114574) (lf 6443114574)) (lf 16175194289)) (node (node (lf 761885) (lf 131954818703432) (lf 761885) (lf 761885)) (node (lf 1515687) (lf 1080987068354265146) (lf 1515687) (lf 1515687)) (node (lf 745499) (lf 8117360104038119899150) (lf 745499) (lf 745499)) (lf 16980598971)) (node (node (lf 8264866511433774596240) (lf 954857688666898476) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4575067281746565627932) (lf 74770817638408) (lf 4575067281746565627932) (lf 4575067281746565627932)) (node (lf 59930162520133) (lf 792723698397610020) (lf 59930162520133) (lf 59930162520133)) (lf 3457327))) (node (node (node (lf 92919001391241) (lf 878287699444989976) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550791341) (lf 9150368772665060474908) (lf 12550791341) (lf 12550791341)) (node (lf 13490512069) (lf 1112496871911751728) (lf 13490512069) (lf 13490512069)) (lf 1958123)) (node (node (lf 14429642887) (lf 1144021519279570988) (lf 14429642887) (lf 14429642887)) (node (lf 97318524493969) (lf 9372080988917983051816) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308438262509879364) (lf 720650711196762120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2023603)) (node (node (lf 2080595991) (lf 1135024766928781398) (lf 2080595991) (lf 2080595991)) (node (lf 3825639449) (lf 9371972915721065496640) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928845) (lf 8781713106670514438158) (lf 123709890928845) (lf 123709890928845)) (lf 68726792364093)) (node (node (lf 55528088969251) (lf 131953878761530) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325087) (lf 806232303759261710) (lf 12819325087) (lf 12819325087)) (node (lf 125909316706469) (lf 8117459195324550135844) (lf 125909316706469) (lf 125909316706469)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 6346382606463792283672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624272048) (lf 135800021286938) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007335) (lf 990888681219424304) (lf 15504007335) (lf 15504007335))) (node (node (lf 927837190414786694) (lf 954870333855924252) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 130304007577765) (lf 9298023790048298139676) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794255) (lf 130849266171955) (lf 1794255) (lf 1794255)) (lf 8855504637150434525356)) (node (node (lf 405355854179819538) (lf 1135014320561684532) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 1466419) (lf 9298276000423524368428) (lf 1466419) (lf 1466419)) (node (lf 14430150809) (lf 1062924286098374664) (lf 14430150809) (lf 14430150809)) (lf 16712114389)) (node (node (lf 53328528793625) (lf 1135043458626453624) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124558541550665754) (lf 9298194964217533874272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523538463) (lf 8781532969282489057306) (lf 8523538463) (lf 8523538463)) (lf 8523849793))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 1080987066072563736) (lf 1384489) (lf 1384489)) (node (lf 54980413792322) (lf 87966299349024) (lf 54980413792322) (lf 54980413792322)) (node (lf 16712081637) (lf 1062970465587003452) (lf 16712081637) (lf 16712081637))) (node (node (lf 1812127763) (lf 1026927928028200990) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 1144046257217454108) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 1062958375723958342) (lf 7449731143) (lf 7449731143)) (lf 140203907735759)) (node (node (lf 237595) (lf 1008913531800387648) (lf 237595) (lf 237595)) (node (lf 101167217918116) (lf 8412580087702768582708) (lf 101167217918116) (lf 101167217918116)) (node (lf 16711753881) (lf 720654011073822734) (lf 16711753881) (lf 16711753881)) (lf 2023639)) (node (node (lf 123708011454623) (lf 1008892088102420508) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977629) (lf 12013461584) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101304993) (lf 990879885126238240) (lf 15101304993) (lf 15101304993)) (lf 3473689))) (node (node (node (lf 22541666164743) (lf 107214867136570) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766217) (lf 9371702679952213475356) (lf 11342766217) (lf 11342766217)) (node (lf 7896134315035445444742) (lf 90165322604580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449976939)) (node (node (lf 2080579607) (lf 1144021519011135528) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622125) (lf 1080969474959999016) (lf 35737416622125) (lf 35737416622125)) (node (lf 3320801289020732096530) (lf 1071986465699643500) (lf 3320801289020732096530) (lf 3320801289020732096530)) (lf 958563)) (node (node (lf 10738704538) (lf 963886881576763476) (lf 10738704538) (lf 10738704538)) (node (lf 1466535) (lf 9298276008120105762874) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 78070694772750) (lf 14832853147) (lf 14832853147)) (lf 16846250171)) (node (node (lf 8265006124671490523280) (lf 1135001673762045996) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4362592287) (lf 891811141637423112) (lf 4362592287) (lf 4362592287)) (node (lf 59930162274341) (lf 8707655926492527198244) (lf 59930162274341) (lf 59930162274341)) (lf 3506485))) (node (node (node (lf 7379382255801213173892) (lf 878300893584719896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128655344124076) (lf 7084360458003596869660) (lf 128655344124076) (lf 128655344124076)) (node (lf 13490512009) (lf 96765009854512) (lf 13490512009) (lf 13490512009)) (lf 68726792478821)) (node (node (lf 2214797321) (lf 954870335063883822) (lf 2214797321) (lf 2214797321)) (node (lf 106114751766697) (lf 9371756731943835041836) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804037) (lf 8117288043145546956808) (lf 14832804037) (lf 14832804037)) (lf 1859795)) (node (node (lf 86440483642843358226989070) (lf 131956429316192) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8120705081) (lf 9298276011418640646208) (lf 8120705081) (lf 8120705081)) (node (lf 123709890863261) (lf 7231844337501482516506) (lf 123709890863261) (lf 123709890863261)) (lf 1139548161054703836)) (node (node (lf 55528894308389) (lf 1026926277821235264) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325151) (lf 78069352521742) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 1071946878650286116) (lf 16443547845) (lf 16443547845)) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 1080949682676662296) (lf 3154452519) (lf 3154452519)) (node (lf 106115221553312) (lf 84667764465690) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143526567) (lf 8781641067768174051376) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 97316511015049) (lf 1026927927893983260) (lf 97316511015049) (lf 97316511015049)) (node (lf 61026184060967) (lf 9298059818845317169180) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925339) (lf 107764152664132) (lf 1925339) (lf 1925339)) (lf 1957999)) (node (node (lf 120409073885339) (lf 954870335869190202) (lf 120409073885339) (lf 120409073885339)) (node (lf 417811) (lf 1080969475362652206) (lf 417811) (lf 417811)) (node (lf 16711868617) (lf 8117459179931387346952) (lf 16711868617) (lf 16711868617)) (lf 16980549813)) (node (node (lf 432363708182921240) (lf 756688309945958424) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 1126004372998078618) (lf 9298276029010826690656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 567503036843933726) (lf 1071941381092147226) (lf 567503036843933726) (lf 567503036843933726)) (lf 8389599329))) (node (node (node (lf 79187223900077411688054791) (lf 3416479) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 31339370061861) (lf 9372080980121890029592) (lf 31339370061861) (lf 31339370061861)) (node (lf 7822338331541218279556) (lf 990879885126164512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983273) (lf 990899676335702084) (lf 16711983273) (lf 16711983273))) (node (node (lf 3556974611) (lf 1144021518340046878) (lf 3556974611) (lf 3556974611)) (node (lf 131404458762415) (lf 6641602572536254922782) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731087) (lf 120958292295760) (lf 7449731087) (lf 7449731087)) (lf 9372026984762366017742)) (node (node (lf 6241361947) (lf 1116999922857476160) (lf 6241361947) (lf 6241361947)) (node (lf 466995) (lf 8265042163909842763828) (lf 466995) (lf 466995)) (node (lf 1117010369560772760) (lf 738668408241160206) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 2039993)) (node (node (lf 106113677893777) (lf 774706006990356510) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723839311901) (lf 693629112828510216) (lf 68723839311901) (lf 68723839311901)) (node (lf 6778806307) (lf 8781532972581023940640) (lf 6778806307) (lf 6778806307)) (lf 3375401))) (node (node (node (lf 39585103028230) (lf 123158389719136) (lf 39585103028230) (lf 39585103028230)) (node (lf 101716168319113) (lf 7379472334386467536924) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 990882084149420068) (lf 1646665) (lf 1646665)) (lf 8255299691)) (node (node (lf 5838725143) (lf 878307491996762156) (lf 5838725143) (lf 5838725143)) (node (lf 288257317273960488) (lf 1080987067146305576) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 14430134419) (lf 639585919246123016) (lf 14430134419) (lf 14430134419)) (lf 2023669)) (node (node (lf 1302559) (lf 131955624009812) (lf 1302559) (lf 1302559)) (node (lf 2023615) (lf 9371846814931498893376) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 882783597659455502) (lf 68725987057749) (lf 68725987057749)) (lf 8389615725)) (node (node (lf 10699552943005363372067) (lf 837768496401563700) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4228243487) (lf 74774777298952) (lf 4228243487) (lf 4228243487)) (node (lf 13134568224772871192612) (lf 90165322678308) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424567))) (node (node (node (lf 7379454317793767399556) (lf 1008913529116033048) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538393350181) (lf 9297969746852769595420) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490495625) (lf 107756703416371) (lf 13490495625) (lf 13490495625)) (lf 68177036656684)) (node (node (lf 88520954929289) (lf 1035935128356700206) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607917) (lf 7822284272944942678060) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364932) (lf 7231862342004387381256) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007157)) (node (node (lf 88521357582479) (lf 1035953271707844708) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526453) (lf 9371909869724328706120) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344076) (lf 8707583863400931000346) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 139104597410012)) (node (node (lf 450388552724029474) (lf 131954818285640) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 4362592289) (lf 78070694699022) (lf 4362592289) (lf 4362592289)) (node (lf 134706081079461) (lf 990888681219260464) (lf 134706081079461) (lf 134706081079461)) (lf 3375445)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 11342766243) (lf 7084324427007554584600) (lf 11342766243) (lf 11342766243)) (node (lf 811075) (lf 792721498770374688) (lf 811075) (lf 811075)) (node (lf 16711999717) (lf 1062957271447273532) (lf 16711999717) (lf 16711999717))) (node (node (lf 96766755192968) (lf 1144000075715338268) (lf 96766755192968) (lf 96766755192968)) (node (lf 61026049777679) (lf 1080981568782778396) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906611405) (lf 1062957276212330564) (lf 15906611405) (lf 15906611405)) (lf 567514583058399310)) (node (node (lf 981871590655615122) (lf 1035935129162006586) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466515) (lf 9298167915131978907694) (lf 1466515) (lf 1466515)) (node (lf 16711950549) (lf 1062924286098538504) (lf 16711950549) (lf 16711950549)) (lf 9298276040562678857908)) (node (node (lf 88521357631633) (lf 1026904287588679704) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723839311931) (lf 1135043461646352504) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321697) (lf 738678305187987488) (lf 6510321697) (lf 6510321697)) (lf 69277554835520))) (node (node (node (lf 13355786375) (lf 85771571191836) (lf 13355786375) (lf 13355786375)) (node (lf 10920724719606218145828) (lf 8264852999531353325596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630279) (lf 1071955128343183392) (lf 1630279) (lf 1630279)) (node (lf 16711753897) (lf 990900775847329862) (lf 16711753897) (lf 16711753897))) (node (node (lf 5704491033) (lf 900827139132686376) (lf 5704491033) (lf 5704491033)) (node (lf 12819226767) (lf 9371720695450234617886) (lf 12819226767) (lf 12819226767)) (node (lf 130855776862350) (lf 129754385449040) (lf 130855776862350) (lf 130855776862350)) (lf 9372026984762097385646)) (node (node (lf 4093911069) (lf 963880284506996808) (lf 4093911069) (lf 4093911069)) (node (lf 417815) (lf 9372062981116543303732) (lf 417815) (lf 417815)) (node (lf 761947) (lf 792711603769704462) (lf 761947) (lf 761947)) (lf 8389615675)) (node (node (lf 123705863905425) (lf 774711504548495400) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723570745373) (lf 738665109102297096) (lf 68723570745373) (lf 68723570745373)) (node (lf 15369789603) (lf 8781541979780278698016) (lf 15369789603) (lf 15369789603)) (lf 3522857))) (node (node (node (lf 92918464454791) (lf 16107724944) (lf 92918464454791) (lf 92918464454791)) (node (lf 12416589993) (lf 9371720694350722990108) (lf 12416589993) (lf 12416589993)) (node (lf 44535120437257) (lf 96761050193968) (lf 44535120437257) (lf 44535120437257)) (lf 16846266603)) (node (node (lf 14429659287) (lf 1026927928967725100) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783085) (lf 1117024660258488360) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933445) (lf 7231817306008113594376) (lf 5704933445) (lf 5704933445)) (lf 2007219)) (node (node (lf 18144022421519) (lf 1008923977362178134) (lf 18144022421519) (lf 18144022421519)) (node (lf 9076653869361316282518) (lf 1080987068756918336) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 558497487125119004) (lf 8781541969884674048014) (lf 558497487125119004) (lf 558497487125119004)) (lf 8389566525)) (node (node (lf 1368227) (lf 1035926880006225972) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 1062947927477813256) (lf 12953575599) (lf 12953575599)) (node (lf 15369789637) (lf 882795692287361060) (lf 15369789637) (lf 15369789637)) (lf 3359035))) (node (node (node (lf 42884040736783) (lf 1135014318682636312) (lf 42884040736783) (lf 42884040736783)) (node (lf 59927477755949) (lf 9297996768450533867548) (lf 59927477755949) (lf 59927477755949)) (node (lf 876611) (lf 108856349261875) (lf 876611) (lf 876611)) (lf 139104127639725)) (node (node (lf 10805780617) (lf 878304193998700596) (lf 10805780617) (lf 10805780617)) (node (lf 132503030800529) (lf 9371810775139363586092) (lf 132503030800529) (lf 132503030800529)) (node (lf 12618104419007622332438) (lf 792708305234821128) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8121131061)) (node (node (lf 720663361889681550) (lf 1144039662764933220) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12953526441) (lf 1144046260170244168) (lf 12953526441) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 792718202181648410) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1040447)) (node (node (lf 99517413531813) (lf 1144031962760986710) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575905) (lf 990869989521514510) (lf 4362575905) (lf 4362575905)) (node (lf 1892455) (lf 882802289357127728) (lf 1892455) (lf 1892455)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p34870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ca7f9c14d0ee9324622e84c48f07126c2108035083616bc2778437086a00442e28fed0eaa15dc29e854f0a9a120c03d864f0f06131c506c1691b091e0e3cd878d0f2e3fcc31786c7141a32443c14ff393e2282c2048e589fe334347f7c5a1098d3fb633d86731cca09d43268feb852609b27f4c0ff00ef098403ac075001a01da7f3c7130ee13f96210849b09de009c21b4fe38cce0abc1364fe18ece1572736c3410daa39b43ea421184b20d7a104c211002208227efc043058a023a7eec17b06bd3f6e2a586f49ed312b47b44fd984c60d7a7ebc13f026a35ca3eec3410fda1f727b2c6691ec93f561af80430576024a2dec64b0c9216f430d4fd38e161dc27e8c421093611dc779c0251de53f3e011825b1f013f361908f809f973f2c09581411b0d3f2e6d781371ad93f2621284989f8f136c29d4fc58842009c21c4fc38ec238727e0c0ef00a93efe1398e55863639527dec92f12761e4449b4fbb86fe073a7dcc74b1cb12b8e5718adb0f222b9a7dbc7370a753ed615f835e872f0c6c1f383969f5f04fc7d74fb3802a3ec616182029f5f052c09a8d7491a322e446b82d111a13eb62d5855c9f570c6c1cb4fa985863e9e333826c9f4b0fec16d4fa389e215da7d0c66b0de93d462568f509f3f0ff41e24f9d83b609c27cdc66704dd3e660e581c71f2f0e042074f9589a21bd27c9c7611c513e4614882c31f1f199c78f482190421b527c6c01704153dd616186671ee93e2e1618f409f133dfc37a4f878b8a19d27c2c29305b53d467a884a71c453e0e26d857e89db126c2764f7b81d60732276c42109da15da27ac38b078113b627a84ed1ef53e060ed820c9eff109c33484989ed719ac33486f49ea33d442538f6a9efb0b0c7a34f7b89323de633286630de93dde1fd81989eeb09cc00b80929ee7136c05380c89ee30f047b7c38b04e53db6210802508ea10e27b5c7631c813da625384b31c853d9e25384b51ab13d960f082729ec7220c0d5888a9ec3109c37a4f5f83b609aa7aec1db040d3d6e2ce855c9eb30dfc2074f5785023cca7aac0171e693d4e24b82729ea3129c71184a704fa11f433b8e409e9f136c2af4f4d88f63bd27a5c4ef0af13d261c58f218cce09cc790826e9e8f199c35e4f458cce09cc00f84989e87199c24c4f418122024c79fc03901493cf616186671d3d3cee38a87709e7300e404a808c9e6f0e2c79ac66704e53cce23e86769e63076c0104f2f891612143088f2d8d8e1aea795c0991e530ae40474f27825e3bd2792c32104193c8e0958ef49e43076c1484f1f83b609ca78ec02500e53c6e01f846b08a13c6618f831d00413c5e78782029e2b184423484509e2708bc16e4f118586023a743c49f1d0d3c3e0bb817906bd393610c8e4c9e1b009c21d4f0b8e561e0a761c72b07d23b0a784c7470ee13c1e012847508753c1618c837b06613c0e1f1840e9e03136c2bb438f862604241c74eff86260e3a77ec54702d2042a77dc35508293be60dd84129def06dc2094ef58156042a779c4ef086d3bc63928e4c8f9720c43e547df90761f7a777c7e9080d3bb61aa81049dd7177437a4ee981ae132c27f47878e561e1c1aa85069dcf03fc0374ee581fe0722771c4e90de9060e390836903053b8627485789dbf0fb435d4ec98e263b2276cc37f07c60bf420747ff9db21ffa735c23f068239ac3db47d18e2e0cca3d1c7a30fa13b7639587410f051fe641b87f89db70c641bb871706611f4e1a087330fa63b6641d882a9d9f0dcc3908ece8f7b20743de4ed78d0a105a417c831105d3b561d68ec69da71c4c3b9433586320cd2768c7410ee13b3e12187331d9b1ef440e88329d970c641bb83309d931a043b84ec786e61c8418886ff03d6060e399832b0f9220b20bfc17f06aa060a762c7170ee5207e1f18414902f207440b47a78f4e207c36a47c9906e1f22761c74d0f0d3b063d387d306811eee41887ba902720ec4094ebf868239ac3d54ebd8dda0d7a3d7c371048603d43de881d0f5d3aee309835e9d731c6c19947e78fce101a159c72b07da1e1c3c486ed05660d7a75bc4791d6b03fc0394eb388b22f3a758c7410ee53abe67d845919ed3ab618d872b0e9a1bd2199c31906653aae1e88ea98e7e0e36189838c9d4f07b411f4ea5902620ec3db4ea38e821e12750c6611d3f076c136477783b208b23bac54f023d0cbe18c832e882f1ddc36c87748827105c1a284129d3b2da45cf878f17413a6e1f187869d330d4c2074e97854e3a561a087c510621f5a228c42308a11f1e40e87c69d2709e416c4e57811a023c038806f01ca0fac1c28e569d230abc35d4e8f81820f22746c37708213a2e20c85cf085d3a2638986f49d0f198424c4e858cb61262741c1e10de93a06270855e9cff1db437a4e7d853a01f273dc2391cf3116c73bc02f00ad39d6156808e9ce7005c0088e7184c201c2737c3810829200636a88011cdb20dc4104e6b90761f4a734c25300e1399e00f80170c221142732c03500f9398e12d80709cc30fbc72fc7411cb1397607b835e9cb70f2c189839b0719396639587869caf1cb4111835e9cab0fa43a68396840712f404941fd83fa080c01046b58e561ad4729c2290c35037e28380df0a75394617882909c9f0d8c18881f1075a0caa126c25f049a0d7a5c5c7250e4e2e2a58ac3cb079a2c52726c5b30c09) (ReplayFast.packedGroup 6 0x92c12e835e9dd312ec022808c8f9700ac03e421b829a3614093821b09463d340ab87cb1e723ba23e5ce2b024e393410d847d0cee19d4380814d1b0a02ac23d810f0e7e3d341e981571e2a37d47a884a31902321468684b51a9e0114049829305b60b641b58239046a0e343f187cb0f6a0cac07680c4843738ac0a68d8504363df46a790331e7212f425d8e2d1c46151c327841b09053cc624d90348fb700fc2118f3084373c546fa81271c5639340a68d851efa353c10d87db2067055c77ac5471e4d1f6e7118045097602ac81c80930cee0a4c16182db1c5a15263c786a28437049c7be8d4f1a1a05346c280ab0aaa3204642821b090240e40ab8ef4843700bc055841b0016086c33b8675090640cc38085b70e7a152473d81e90fb6032481dc7fb09cd40e6240864f021e38b481bc38b1eeb12f47ba50338cee19d424187010b6e1cf42a48f8983ae1f5a10dc21b042a0b627bec14d1b0a02ac0938efc9e2b049c0a68d85059607947a681571cae3ba625a8d4e9caf128c04c8091011a0ae40228e2d095e388a726ce2b04ea0a141408dd71bea07940ed8fe3096638b241dc2ad012520de18d8f88906300e472b40df8e5e037a414c4a51921060e37f8182904f0a2481948258e4e3ba2411c7251c99181e39286068c131c9430446058e4a1812410c419085910c620c8430903b1064217439186260e42399c7210e6513fe39384fe8893106c22444438836110a223c41b088d0cae188832a888b106c2224809897a3df23f6c4b91e291efe3f687be8fb320c43ec47b590621ed23d4c8310f51201640488048ff720243fd41d7903a075a407c81d101d1fce40e87f2903720dc41047a5906e1e92406c83710191f8641b87e0806f20ec01b47c190761f0236ac8290da91f6e41386d48fb3208c36a47d7904a1b5232cc81b0cb10d063ed83408fab1f641a047b58fae0d023d9c7d50681075e3da81d68f4b1ecc0eb40378f4a00da3d4c7a9006d39962588e64a06b009421c4f0788423c1a751c72b1d453c362108f0c9d371cac74d445588461152226c42308991e16395878489b3109426c4437884210da3c4c72b0f1102d618f80b486630c641984e538e5a394a30dc72d0c35393e3848e4e88a7108c229444f8846113a2e1c4270b8510d62108434887b108421e443b884210ea21cc4210871399e25c8e668a0f1cbc2834fdf897a3f7a750c28d1d412e2e3908b8aa067026415681730122124474f502988361e0e29f848283cb1e0c7118df503ca409604c8f4b808a12ec73a4ef5824e3bd20f2c7831c4637d46438c831a9e07940938f4b025e40946c2501f803609a40914ff585123a7a7a5cdf50f06388c6a78ff51c56079409390291c3610642a785af203e07940938d0d0a9e00ac03d815702421dd4007801b016609547a590318512082a7a5cc87190617842f88f4aa05f082c816c2070e363b2a815c255041540a62a790278b5e20fa7facd4f1bea1e0c7118ff503c93fa625c84989fb715347ed41e59c56405c7f481e49e63008c7985025813611bc2d780ff00ea071c12e824b02ea05c41af41e59a1a00ac03d8157204a36143ba800f0036029c0f287750166029c00d800f0a9e04842d7883f1c361064813901f9bae0a142e784310cf6136c80f502784aa409c81481c901d603141908289040d40a617a830114b5409e6438c8304ea081c105871b0bc23d2e1ca86f4907f126c7a541e582ae26c441f800b0b5e071c0e580eb05fa0bdc02980c503ca0c841038dd6a04b3434811c02b203705a403d4fe9813611bc7f45017829a3614804c0ab1df91e0e6fa87831a9e400c71590092036405a810c485091e15e280dc127190e320c0978d850b5e407280bcd0d005e386c22d841b085e17142e78dd704aa406c20d8c87190616bc80e8d85015610b422284db09f2405a80fc7550af5407604c81730eea072c00a80b10812102c04582b106bd406e20d8c83029a3614055842f0b8a173c6eb8255085a111426d84f90b5e405e80b90198512082280bc321018a03ac29a87350e6e0cc280ac5df0bde1bd2809c49b084213bc21e501185120ab40ed826b1d3e124433583970121403e3bd86a2a01338ac04c9008a01b0794062500b897a0ae435d50098936108423984ef1fca10d421b8dd70b8a003414286750c9e38b4794c4bd1e51401e14986a0a00b102c7fb50038136400623c8fe89fff00d420d805500ae01ec03e844501a60f5c10b8e6a9ffb1d1c1384ffb80aa01ec0758157038d1e0e03c87831c553fde01d8ff69feb04bc6c24fed88120adc1854cd38836111402a84f901d616bc27785328f071e0c69f8d4f1922334c7f6809b1fd13fb66a78c9108f2334a3c1c7831fea3fb27fbc03d06bd3fd622b84c49fdb1e0c2398e1b1902321422b8035083610bc22284471cca01ec2e7821d07ae035c73584791a1939ae02b805506e239aa779c5c50cf51f161a087d710621f1415247838f0637d47798ff11be13a96752823e9de7108424d8ef31fd91e0e3c18ff701363fec70d8d0d0b5e3fd27fdcc911fe234227fcc1db1fc53fde2d78ff71c363fd47f48d0c9feb00d420d845b085a111402a84db1fe93fde6488ff11fd234227f8c45909891e0e3c1809b1fdb108424d80350b5e13bc21b8435002217147f687550aee153c03d8ff1192228327fac4f901d6)) (q (ReplayFast.packedGroup 6 0x8c847c5ed041541ee36485ed0d1d3a0e13a81111d06196c83d8dd704f241fc6fa507b8cb6127413a80270bf241ec2fa86930ee61d1c7ce508583a209c283dc2750cc241ea741ce2d04ea04447419085211b375c13c8df52117198483f5085896e127401385f9087211ac843908185263a82741c111093a108413a8c83190e42148408df504f2375c01385f90cc23a840ed85f50d2612641388e830e8a42261f28faaa10304443309080a10f1f2c6865081a1020442741c1170aa2154c74182708beb12742fa86930e2a10f2842c079097d420e38a8772a10309d483fc49d0d9217ac347507d806a106c005807d1fd707447f5507b893a009c2fc86930aea10f283cc4e1104141de12d806ca0eb11ac01f806ea0e702ac099810aa0e31d441cb506f8b5e15f2826c02b00fa0a4c1378e9f209a375a836c7610cf541162e39044a0d7410c337c66f0abd41a600a806ea09b39ec8268e22a0cf3b0c36050658c221132831c439086e13ac38c85df0de941867ab810ea0bf16742ad505d89b611d421b505b886e01bc82bc50f089d3dee1f88f7a9eaf07447b74f4988b6208272bc0ff00e939360158e7c8e9f0abc185425183ba3932088c1111c5209446a7874f08f6128c72b81731b0a12cc25681371c5a388c02281731b0a055c08682c31e563d2272bc1111c5238ac3a782511a9e395c6fa87611ead1d3e1288d4f022238a482b815702e6361429f81111c5204dc715874f021a193c1c58e2d05863cd425e8f21002e3caa82bce2b022238a41288d4f20ae37d4140903d09021d840a381111c521574088859d1c5140a625d9028a0af07a404c90571c59416624782ad0121415e32782ad01160114814d0291c453ece25d80450bf70a4c0494251822238a4715825108fa12dc71685fb20793e4e1498ff48bf70a047d98df484a30444714814704a237d47158281022238a46408c850bf619ec33b85c50902193432886530abe136c27084dd09c6386c3eb8f07101e3434015807d0bb20a4c23981e308760a44008826c8bf738ac0888f928bcf179c2fd86f4a0871384218489589ba13ec05684ce84a309440888e291c56051c7148fb3207a12043b08f5a912311dc21d40f781ee092a128c1111c5238ac716825102ae193c8218df5209622446c281370e9d224604d8c83190e05d40b8824b0a7e120c20c841b1c36388c012803f08d601c23a7c541112a042a128ce2b1c5a09448218df484a338ac71681111c520944448864f207a193c3a78293201d225600484828e9f0a146eb81db04ea09ac1c58e9f0e9e125c24584910b32321c0a3902f1b0a047c05988370a7e120c2ae84190ce2386c2fd8894a05f1504802c0ab021d227e23b8074912338ac716864f022238a481e81b9036a38ac1428dd71122388c44f803f0046401244fce2b050a375c13a81b903763434015807d0526095418148919c56415c7164251822238a471582511c5a193c81e8147050a375c0ed8275205e3434015807d052609ac74f874f209638b4327853f02d2120c6c288910726162c3c2889ea00b094c03642519c5a41647118e2b0c9e0444714903d084638ac716864f022238a46418c8704ea0a148028dd71a1a412c0ed802b00fa0a4c135853f02d2120c6c28419022a0e4c70d80270042011c024835f04a217cc10550599c56415e08890571c5140be04d802304a640bc0e550578c9e40a2802c09b1906321c13a82851bae008c12981db040e082c38d8f05039a01b42049004a07b1d8433b41118222128c82b8d4f096612b481e8e2ca0af12d408850558972413e30886baa09734347fcc02b00f53ece13a82851ff2375a726c5e10c16170a0f4c099057212f404841e583d2002a088c1111a9e07942a4c1732066361210dc4bb008a3c420f2c5af0222353c0f28e4d043638ac2a48e2d097a3ce4686904b1f661dd2825c2c31b0a12f41658203002e00a40228e230836151c241864d1e4209b472a829110121b0431285ff088e116c7f28e1a8a93193c33b87550a920a4c82587750a9e00542be8485012515262a482daa097361414985470906106c71186178976011404941118222055c0f282cb00f601fc01a802b05260a747118d0d1c5a199c790861705963c8433384b90846413c71546178972395482541118b5e38ac0f290431c5a0b2c30b854f1b0a05a403f829302223c8230bd0551c9a079410d861705b60fc477246179c5607948218e2d05960a4c79081110c2e3612088c38b02d2151c03d80010221185e0f282cb052638ac72690431c5a3c843338299052a415410d8775072a0e4c00d80a7016202cc136829103c6185c8268e23006a10fc2838ec30d7a1b042ff844708ae03fc31185388c2f199c6418c81190a321c24284b90afa15e471187550e2a106c01a867b0cee1bd4005807b0b8a19442e1861702da075c1af83610fa9415671581e5208638b403c82cb0436320c6438d0d013e00ac0e381cb00fa01ec0758381052605a40298d85045e3c843ba8393002a006c058905386be4146309822ca09f046c08c84990fb6126c6eb82911c363a2c13684571ccd4136761904b8c221b02824c5891551411e12d8072a08b075c3ea50438c9e0a7481f807d00fe16340028482a0830a74732503f8c9e0a74351503d9c4601143088f4d88da114278ac61108a1097602287ec8497) (ReplayFast.packedGroup 6 0x3df425880791a1a00bc08b85af209a027c7fd504d822212c4686802f00f6055c08b828b1fc6006c0b487751b09404e20d8457214a37d42df8f7d9c523b86270842c8b7f044436485af093e045c6418c871cca0a4c330828b04de09b434786910e8e16fc2f486f51fb63b8244ad0810962421a316c4b11a1a41fc7268df48a93009c2fc9012822f045c44a803f20fa15246a7862d1e2b38b44e9c4b91e29152644a8117012a1524774462d93a60a4c08881170c5a049c84e8e1b112a42a46eb8f7d096e38a4826809b00fa42fc6fa504d8c5a049c84e8e1b112a3df471484b713a60a4c08b907d209a37d403e800105b208bc85e8074a09b045c84e8e1b02220a2c13086c9209a0c324e9c117112a00fc4e98d4f097642ba4e9c111022e18b4093909d1c3622548548dd71efa12dc71489d3013637d414e807d217f000416c904309c207bc06449d3824e427470d8f7d1c5212dc0888117217637d414e807f00fa055c00089d3217b03ac27080c693a7044408b909d1c3618b444a803f20fa42ec6fa86611906321c0378075001e0044117824f04c609cc0a982d5072642fc1f8835f13a6073428480e8a1770a2c13086c9060d42a63308127051a076c3ed8271014e04541c5909b1b09225608b8e23112a353c01c90a9022e388c44a8d4f012a00e484e8e1b024e03fc6418c871c5a12bc85d807504c2093c1318f0f1e72022c15f90bf209642f285fc4e1217b38a42d7840f039942ee23c8116a1730a34848c1db04b64242859c4f90a65225608890b31bea049c84e8e1b1cca0a741498ea11bae12c401a807b083219b46408c8502d236140a68e29208614fc44a84e10b9617442af84830e761f6432c499d9042267406089daa16f320c64380171fee09cc1c98a0ca167400c08b50a9897a0b0c85750a1893a428284ec111022e127484e90a18bd640d284ec475022d41fe330828b20fd41d60129074a0fb11bc08b504d822e026c0d9807508ae41e208bcd0d0c5a044408b866105160a346fa8dd704724134711907d0976011485690aea0fb34340888661022e0a2c6fa828d1bae41347118d4f214a38b425c86110d8612d435d8293210d41360938239022239ec73b8e1b08ae12742f58439086a003426d84ef1c52405c71684af214a353c82590af05263a4a825d0290902417a80bc6c30a7e42a4345469b8eaa1a2a08bc1171c361a6c80b8e230972412c6a782c3008a42ba825c1111a1a405c711904b1bea12e433084b52099412e25c86610d8a0abc82750178d2e04443308d0d08b620748258d4f202e42746fa504b9a1a00bc6408c8509623994825907d1cee0154223821707ae03541b885f510451a6e68681171c360444716869b1bea42946a7909d1c4612ec02290af052642cc24f90a0a167427471184bb008a42bc1498423022219846418c87093242cc850d0a11bae42d611c8e92a143044433081db214209c2859c5650a9615347758692a15f023c0cf8092a13b04443308e7b1bae076c138909f213a38a234dce2d022219843168d0d215e388c8128d4f1efa12dc3e58e29052609bc36490ab0d362c34858c3e90e9a1e12857c1110cc2343422d8821103a1714364868f093e13847144eeb8bd23baa855c419213312cc3c147d78baa203c3eb508b890a12443475017813242622fac8170fa9045e686862d0222108424e86610bea375c855908b1bea08e480b8d4f0976011424c90ad04de024c08b9070a15b0a4c16c50179a1a37d424e90a51c5a17ac80b50ab822217d46eb8661093a3434711802f211637d411c805708ae17ac21a8693087215d4279801102a61dcc1ca8270a117422c08850a98eaa157a853c6c50d1d429625b8e4ca147196c80bc6c30d1d18b60888c83190e18b46a790a3202e00e404a80231d420afc15d80fd20ed428e3168d4f04ea04446eb82791bea1984156809904da005c04581a10d920c2280bcd0d202e386c3168d4f04ea044433081db04e24274714909f1c46428625d80451c52044475082bb057e320c643815309c205cc1ca88211dd2115c0db81b1089e114428085050c1a1bd41af873504b20cb41c4509f88b641e284ec38b024e05346c280ab2137151c087509983d21b1415c81a1061142561568ea0a127151c241508d893e1b2412a85ed0d2a0c34104876d1d95405e13a8111211a044413a85f5804e17e433081db0bea083c105900186f20cc2741c4eb09e61bd2316c27502223a0c70d90010cb6405c13c8df51fc61b141578017002209bc849809b060e0c240d9806f0c5a3b0c35c509384f237d41578d0d212a415471150178222196c13a81271bae405c75081db052609c4732838b1c461f6c7be80a7022a38a46c28541021d405e6eb81111d420a4c25a9086a0033a0c70d841904ea049c0888e2d096e424c6eb82791bea198480081b701363434843802b052601ec137826d03a2002c80b86c91c520c14117825f00a614fc0b484831b0a1a6c1c98395065e1e1405b8b3ca0033a0c8498dd704f237d471684b71c36400484c4e5d8a7e156a07ec0fd1cb94266088866104f237d413a8c83190e3434843829304da006c00b81df2096055c84a8e230d920c1c184825f081206cc1af90978a0a03a284ac45b1cee07b440e50939c5a12dc03c82750222198475081db052609c484383e52122094c12382c8a123))) (q (q (ReplayFast.packedGroup 6 0x17144e9910aa1ab43dc0e290d4a20717ac21a50f780ee36b409c81c52202388c71590f7220601dc6d691110052058c25a802b006200cc0008c81190a01fc23289d30fde38b41508ec1222f03c40ca836301894456011806f00e6094c0505103a22200a40158d0d00ee36b47458dd70046058c25a89d304b601fc40e8e2d0b8a440a889c04906bd444603b8dad221f12d487f510d8156031a87bc1c51c3643dc8808e23093601dc6d684ef086e00344e98e2d096e43fa87bc02b21ed442e716829d1bea198414591098d921a3a883c035096243fa882c64f0ce9440e14e8df52063076c81846738c9e19ca880c035096201dc6d690ff82c601ea87dc64f1c5943de7e88d0c838b11b40e28e22a1bf11b4711442d805601520e2c03508ae01dc6d684791f82343208bc0771f8236b2088c26d04e208841f282c8816f18443224077885a03fc21690f7022e320c6438077016e353c01c809500ea098c12781c4816f044421690f72142386c05b8e2321f6044424f81171906321c2d79087202636142a785790afa13c427490b78ed61bd484f90178c1a28360f085c2816f10b487b80771bea283412d8dd704f204448508e1b04c608bc20c8117096200d4732807b0526055c85b8e29028e138482185c503ca029c00380ab03e6361405b811d141e09a480b41e583ca032285bc1170222320c643849f21be16bc0e485790afa13c4274876b0dea103c1ee8f64941b044421690f72142386c03b8df5141a00a401f8e230962399403d8293053a38b433086c3216e1cdc324864b0bfe1714224843121fb13e426d8536941b10b487b81112142386c0398a0d21f7417c71450178222045c25880351cca01ec149829d02ae38b433086c3202e3cd424284890d7a047c72a4a0d802228347118111093e045c6418c870b5e421c8098d850a9e15e42be84f109d21dac86dc66121b528360078117096200d403d90df02ae047c50650f982d23c9a03bc09b00ed43de23c842ca0ef008c83b50f5814e047a879c4b502d201fa878c747072d43be76087ab01e90716787808b038a43b61ef840ea1d7025425e8fdf1e1e3ce2874c09500723c4625e8f10a1c716bc0e34f2b897a3caa84fc65f213b197437a504b8e360cd2809c0ab025e3bf226ac447052617fc35d442d8222343421684d5202637d484e8e292096388c25d909f1c36417e29f814709c2417a84fc49d0bd6225421a8dd709b609e411c81470cc2438a825d09d1c52404c6fa81112096427c70d504b9906321c24e85eb112a10d46eb84db04f208e40a3904b21ae438e2df853d0abe156c3cd82dca1af197c32e8e82a097128c825509d822e04446418c87093e427421184bb008a1144227860d0b5e140486b8fdb0eda13c42c050d7893e12642be865f1cfd432e7ed86f50cbe126284ec111202637d408b8e2321a6435c70d8e7b1bae438c84e84930a9e432a871c1170222123c84ec5af2139433625e904d8d86196c2f690cca027404c8128e22a027404c7148c871906044436481e91c5a12bc20d904ca02740940888e23083600bc86990d72026386a316c2c304e516fe210849d093113562168d0d0222353c2df862d1c46438c3168e2309aa34323b9c70b0ee5439e2a983950245135608886c909aa38b432d84b90c221aec861c29321b9135608886c90056045c25b90c300f6006c00b81570cc20a2c0f081691b0a047c247848909aa17a434750e58e8e1dca770c28b0d1d13566418c87089e135425a86f500f6154c506462d9c523434088862d1c36116c71481110c5a3b8470d50e18bd21dca316c49d0bd618b421a8e2d09b6196c0a39016912b127444a45bf9a9e10b468681110b7e4384871cdf5214a43747168293209f196c25c86c3209d4386088849f1a1a00ac08b8c83190e1b242d7908721be15e42be84e909e21dac37a865d0c1a1a3c322864105e20bbc29381cea1bf153c6c2901b896a406a86dd0db0de9437625a87caa1b718342e150d98036082a7e2c65b1fd122562fc8fc48b7f353c2168d0d0222388c86985bf1bea22546eb82391ced22567118895022116fe2df8e22a1a7127c22d90d31c35435e08890d5893e434e2f584ef08694346364849f0bda095414786950c9608243b690cf86fa0cc2216c46d085943361289048a19719841468ea103b63a1c13882bf0a9a3eaa864c28d0415431e2a6854f1f55431611c8056a18712dc3e5829321831984145826ca0fb127c2fb85e520f942fe0b980929efb154437a442d9a1a04446418c871c463df46a784731c3610b436190bf03d239ec6fa41e9813207a415c8fdf02f205dc787824d08160c2a85fc1111bae42f61618ea0a15300bc2238e77103a20842d982190c0a1c1c853c815101a1752824c49f0d163f263b6876b1fb63f2437a442d9c46115c2168e291dc3106c770442d9c4600bc08881170b5e388c7168457213a14f42a78d85093e12bc20d80ab025e10b426d85810906042c22284470d323b74824509d893e15e4846c4db1041404e6438c830222045c2d78099203a361405590131bae40cc0e380eb001601640f3881ca10f127c2f485dd20fb3f6c2be85790ed63b8a826c0990a7e120c29f81110c9a0a2c156826f04da0e2c00b808b02ae05cc6c281370219404e147908c9ff7196c14790a69efb388c20d84571a1a11cc70d90131c5a) (ReplayFast.packedGroup 6 0x45c2f1c039190104566438c83038a353c08b903900c2386c0128e231426343408a8df51c52106c01c82691c563d442f18093058638b432787828bc707146a781170072320c643817b02fa44c47ec80eb00e509a60128421093a40d421b85e321ae39d474141158072025c046807102f605f4125406180ee36b40308e290a7e167c08a8e1b09c2156a08ac0771b5a38a42cf853f090a045c012905d0ab501865098e1b21be38ac0e28d4f097a38b4248848f2072179c0f18117007201dc6d68c83190e11e48999135059626dc0418085022a003c008806300c21dd4092826d07260e543c2860f081a09a43bd84051451183e1a387370b7a1a0c77b86470712186c36d833484d301dc6d682cb0922045c23c9133038a353c25e8e2d0bce078c197840d080a09a416e80c103de10c2134c77b080a2cd208ac4790922123c246848504d200841398115014e02cc0588393072a3f6403980eb0206031c1af84db045a183c73f857e9fb3093c7ec4269891e006c0ef8125072609a4281c10301f60d7a134c1df08f201cc117826304d10456248848d0042045413942698922123c242801b03a2078409281f507260e5413485c506be1a4c07485031cfd26de03b8dad038a353c25e8e2d0922045c23c9133091e320c6439137001e00444db90e702460e4c3c2877b136926de248848f007226dc87a8089024a099c4cc810301f620ea89bc479007201bc038810301f6093c41d835f02fa022a4dbc491091e00e4075807500de08bc007801121ea0a4c04482d5024a063413389b6a1eb43d40455135822e38ac0e28d4f1bea321604b8c84a267179c08b81c51a9e09d413c8df5055a025c739826ca1bf07146a784bd1c5a179c85dc5cf1f9b0a148824dd782ba3c8a642c2ad2175179e6eb80771b5a04e47e685e71c52167c29f855b09b613848698e1a8bcf07146a785e7097640e4211854f190a045c7e68dd7004607146a7803921be01cc07585e700ee36b47348df502720a044e98e2d0c9e19d42e290c90fb5437e08b825b1bad3f362f3846f022d179e6eb85e71c363ed481c81171bae008c0e28d4f007201dc6d6813921be38a427090430b8a096c03980eb1f9a032a86fc1c51a9e045c6eb80230072096c03980eb01f6040c86f5129885624c286fc11704b6153c03b8dad0272008c0e28d4f0072320c64391292192437c010820d091a121c24a8331107613c438b809304e6044c2bf5129822e008c0e28d4f0072320c64385e10be244a486f8021084a125437a883b072a09ca894c01b01661bd41ca866b107609ca87ac11304e5437e0e28d4f1906321c0ec90dea193006c053820d06420312839c6cb0c9540e603b8dad223e3612814c1db21913ed623c811690770aec7da45e79426343481c8117004638a444a8e2b205201dc6d68141038a353c01c815521a6136c27585e7206a122412d807301d644c487a80c68bcf10846418c870866179c2a9883b093139a60118039012e39a281cca131c52343444a8e2b205236142a08e2b00ee36b40a08e23083607146a78117007202ac8398157011a025c6fa8f512072120a893c59f1cb939d62a984989a1b11d408b4c81812e39d2509cfd1022d20ee6418c870cd6179a2cbc63d0d1d045e68680771b5a07146a78c810b2e045c41d8e1b08b6388c25d8045089e284c4e984f902ae38b42cf853f224d20ee8948d0d00ee36b42cb8c81038a353c41d8e230976011422784f90b3e14fc50981570b2612cc3f68e2c942707146a78045097601dc7748093055a029241dc41b005e284c03b8dad028215540e28d4f1906321c077815500a608e48068df5014e44c408f811d09121d44831848f001a20ea898c0771b5a055c2cf8196942701dc6d6814114263612897c2ad04e5284e017841b01de02ac8068052822f3434640859700ee36b40a08555038a353c08b8e2309760114227859f142544b60178fc0a253375c8948e1b20be165a895c35f0e6e192a894c59700ee36b40a08c810b3e14fc2ad84db21a5284e07781551426145454951278966164a869c5f31e1940a60e28d4f094640a22cbc0771b5a04e471481c51a9e343464090d31c46011425d844f09f2108c4e98e2d0b2e36142a78c851a1a32048698e23038a353c02289d31c5a12ec22880771b5a343407784b30bfe448c1498093224b055c2d28196a247193c350512180ee36b488fc15d223b151c791511b868a060288cc5470215165e25980771b5a05742a3877b0b2d434e71481c51a9e320c643811708b6386c210849b09de3f9486984351bae38ac2e285ef0bbe0a147ed91051c5a12f47a1511787e20c12806d00d0015045e0178116a22312b42235101858e3d0287dc04100860d7a814c4bd21f640a286fc35f02fa0e4c0924fdd804e12242a985510bce10f2752c17d1fb9320664090de990b3a1c7154c819a1a00bc22b8116900f08647528822838b071471480771b5a05046408c85220212d40b1859f0a7e443c2c9859500fe065c0cc855b006600c41ec836d09961f7440384fea217005c10650f79d821edc12150d587260e543c24efd8d7a187436041c580ee071409c8dac838b435470d90f72202071403b8dad093e388c6408c85222200a40008033006200ac25a81631dfa01fc88b8d850a9e442c40e8fc51c5a0a8476087ef08c93f162118fc4a217)) (q (ReplayFast.packedGroup 6 0x48e63ef8ea8a46f01441215235842e08fa919c6ff065548c61bb87d0a45f094c105522d87da1e22915c3ed1cbd48a62e2881ca44f0f84208447b81560322068c0d108f548361be87110665135625884d488f7033c906847b00f5489638e8ecaa4471664263522190ae0082781c3831e05487e1c2835ea43b0ff43b2879ea4370b641b582daa43309dc7d2521780de18f40365215849218543bb418f80a2063c5a85213847209e416e52118956483e2d384c6a41b02bc067810aa327464c2e9520b905a1cca904d0671e69408e25a9022a40f16a42635205892a1b02901c6b10d9547761fe91dca403168c264499781de265a8ffc4bb008a3ba4227815709f2164a8fec35904c947ee1bd832ea3f303bc02d51f78cce1b028e7c5a3239d47ae71c84a723d6131a8fac4ab098d47ce01f8070a3e30ab404551ef894e13028f6c03102be01ea8f5c5a11c7147a61f18788a3cf1dec4fc4f8d801a3e328f2c4af236940c60119030a3c716640e651e189563fba8efc29d05b147763b283c482e302c40b8811ea3b727044df91d986f20cba8ebc04513a547562fb85e50de9474e04981ad011d47462cd91cf894e131a8e6c4a70989472e012843aa3931d9c8e3c64f0ced471618983d30fb9470e10c91c18b66181a796c4bd05723cb28dfc4a9098d3e761468f9c8faf193c32b87d689ab00d426a807ca37b0fec16e51bb8286167c29f8fe0a373117c41051b788e613bc5784c878a7e167c88781630052321a8dac02f088d3e0e3aa8f82a36717b43465113808e444a8d8c5a50b42370a8d7c3ef024946b60338385020946ae3bd869ea35320d439951a780563f028d2c145027236c27acc2fb1eb1468e09a9008a34304d454340df81be14c28cfc02f08b60152766c23f1d9a1cca8cecf8105212bce180841294432bcc51080bf017a2cb2510ca211421466e3338fe988463fa2511c0ef0335288651080c31445466610c85b31cd9465e02284bb089d419625c906495132a04541842b151146561c08410a3271ccc406882ca323117c261518f801a442a8c6c4a909893bb61c08eed0821462e2d184c6a3130bd42094af3942229bc0608a8295e3126c21a443d87de1e221dcc72106ea033c3da43b3804e10f21d3c3b307720e9c5934a5394a62ba4528839914a92ba6529839d07462baa529ca5315d20ebc5784aeda3122bf4576839915e546268c48af1074a2baa8c4c39f07622ba206cc0dd01b200828c3c4ab00f9461615e82c106bd460e2ef860b141946061408dcea2ff17747ed517d81c600828bdc31d03c23f6a8bcc1db004608328bbc72d0e561b028bac287050a371a6e7d1731bf20a0c6e7517384fa09e46ec517187d60f9c79a516f89e23f6a53ec2910046027a539ca7314fa0e94553516d894a13128b5c72d0e561ada8b4c02b00ad459e0238450a2cb3fdc0395163801e0034074444b8a0e112c29d5161850219da8afc1470ab545763e087b68b0300d4223457b8af612242c04445806a1112418c02508d620c2307c0250c1d456e3b3855ea2b319841385157897a3ce28aac38b04d5454e0178444a0d71064270814720d6120a8a8c46f00e6146c22746958c5e082a346c68d09161a523a2c0511d9d1d0e3a187450931453e238803f13a510be20c845f085d45363338ff4a2971d043b751498dfe1cca8a3c3dd1f5545160dd8410a287011425d808ea2830fb43588ea2a27f1aac3c4513d82260e5a89dc4ab098944e632d8690a26f187400684509eb714fc7ad48079d16201c40e502b804e076c2f9902aa02314fc2c84827904e404289ac28903b6125c2a7854d1d3e09c41558faaa2671dec5ca51318b4e1302890c7550aed201e017805500ae111c1b88806a1eb1ef43e650df847e437c2ea41e98d8e07a280ec14d2039439e0a6854f0af1437e40687b8a1af125c2bc50a1871642762a78122a0bb040407c835e826f04dc2a0855aa0b705cc0e350398e52190a7dac6950d1e1d0c84e4f7f8bd6428a792c0270be610f278ac5a9098539fe25a816300fd39f600a80729ceb17147924e2d8cb61af2316c6670c5938ae3a38faa84f709ec03b4e299fb201b2711c3d11d2d386e11783069beb173c2184dad806a12c403d4d858a0a113a6a7c47900e9343623b90a0990f164c27c844e99070a7403f4c8184b60832418c4bb007e1144418844e942712dc73e49b7805e116c7e048d18afa15e438a87430de91e0e23689d28c1f00e423584bb20b5179e2e281f884d313bc2338436838b17cc10640bb817607e208bc4b30d4101de2e7910480c307146a780610976045c03b8dad1906321c09c85e71c5211bc29f859f224e44842ae84e11b0a386c13487611c55179e0e28d4f00c212ec21185e7022e00e45098e1b0c1e37d413c90390a9e3a1c71585cf1d16441422b8f1480c301dc6d6813900c11dd63059048822b127c3474061838a353c08b80771b5a320c643903900c204547da860f0eea1e0c714883789c2449a3c1c54f1d0e004c212801d093e3dfc33091370f060204092839504ce1bd43b685e90d251e0e2a78e87003e1094330849f1e8209cc1ca8113106e1db4278857e8eeb179c6fa827900ee078c08b81c51a9e320c6438e2b0522173c8828e2d0cce0b0c136801100723d040bd817d1fb201cc081840d06be23440ef8021023209aa307c1c51a9e) (q (ReplayFast.packedGroup 6 0x825d3c72f01ca0d7a1cbc72d207107de1bb9226822b1984156826d002e09bc36481150116023c183830907c2121412f86910e8e451c0b98410822b2f8436490950cc22fa404c81f7177e313c60e845f09523c5440e8c570b8a04520fbc661055a09b400b90950d9202641378be9072e07dc1828ba70b8a43cc2178bc6974f0c44347868d090a127c3a39231012644f453a8ba71846052c61b4ba7827e05046444397985e40ac03041f7845e0e5c2e281f6872f2f8425482ad0d920264330826d002e09bc5f4830f0d1e1a34242849f0e8e024c1f3839702f609345d38ba91762117c78a41f7862a0c440fb4be18d921984156826d002e2fa461e8f291e960c1c5f08cc5196208bc22f8e76987b1b2484a8661013240bc62d8c3d191e40ae09f902aa05f0ab4137900f9d862022656c6210609310e259900e97d31b2407b8c85195a40bc6218be8a05f03dc6428bef028a40aa7e2c45922d932b63648cad01ee32145f780f7029640ac85c8be8995b03dc5ff8fc5094612ec65a8ff1195940ae1898311050643cc7fdc3c70b8a1d543464fc58bc62ffa0c7c18d031d3e7614391c895d311cc83143a7874e2ba2634c12f2009312e254913098870a3c7fd444589621112609c6fb0e652f6e1409174904f026441347a586ee45122ddc28f20f5107e20f85ba83af0c540eb44cf862a1e9220ec41d099d060e18881828d7f0f8435f4bc386d248ca2c0c4b10b0119a6334918297770a248154bb786d24522506c133205d27763308f9c8da719a450645a38e2e3c12128c66304a1072e248869081ef2f6c24f8c430da6404c20c8079062e0c542d180f7182609d44ee8423001600ac5e18bb722a2153c5dd8fc51d0e053494884a3053a027c5e9807f098e055c16d859907e2072a609c66117b6127c6218079182617b47508f9d21461a4c1f2876d05920d1c1248c2b86620822609c5a301ee2f6c24f8c430da6404c20c8317062a277487c800b00562f0c5db854f1f8a4a4414e83fd05b503de2d1866117b6310c3699013212209d4146915101ee09d424f8c1318d2312c615854f029a4a3c2e2929d0d0a32942be84ab24454a7624f831306224424345515186260c4409f83ff0781424684885a30cc22f6c24f8c430da6404c07b90f906260c446348c4b251e171434991098eaa0ff41e150f984fa0a0c6204bdba0264a3420c8317062a002c01a802b195a03dc5ed4c438516310a4eec419062e0c544ee8bcc98871b4c62190f9093e1b24330907b0d1e171488490f3189d442636990f325162efa87cd28d08322f6c015927e98870a2c6214ffb893e0984364802320f617b47fd820b03b207742488479002e191432591510c35310e2d18c43093e1b2436990130cc21a3c83d85c521e603dc62550f385064a3a621d013251a03dc6564c0b8bda310a369c419062e0c543698bc713bb00ac00546d3a026168c63f80f788e203da2d1c419062e0c5401a800a81ef277407b8139028a308a07bc07901ee277401f804d087e0cfc18b833d062a0c4406280eb222a168c3698c23183a028414182cb0f5e07ca4eec0f720064a34189831118162774644901718e5277624f85af13ba427e2a7814d0af9302e18983111812302c80bc14504fa3e0e1fe83c093bb0c4c188875513ba302460589df828a09f41e349dd8ed61db42d7849f061e153c0a68fc50af24a4476e84db09d2269c0a28bab213e1bd42d0877b172a1a0480b499d89b60f1c3aa857e8da7013419f8337062e0cf43698311134e031407580f500de01d43d58023102647644ce842b0c0e277431089de975b136c2d78578934f0c5c18880c881ef3e0c63580f72026305a07bd28d196a127c4d3829301ed269e1458661062a0c447508061189e0a0c88440f7896a2eb4187807f02ae058c6178061013605347f98145134e003c15580f69f074a3465a849f08460c5c189831121f2128c24784b925220a7403f90f302c6305c617814d00c2051413e83c71f06032287cd28d196a3a1c29e854f21f2305a94dc40505b54a661ef82c8a21307e42e29108a52f09e494752958cc21a42949c25b00e94a0613e92809dbf3b7c35b522f804648ba948d1e119894a3618b831109c24a32947c315062207e2946c14701914a2e255928988be1312943c46b20694a160138268a5070514062528186260c4409f927ca4ff0c5c18a800aa4fb0fec1e0424b894a11748da40f7849601bc07b8070849700f401d80fd049601d293dc59f0a7e457a93cc29d1d2549de30d86448b47168c8fa52758a0601ca939c039012a3b9a938c1791fb149be254918a9ce3009423b8e70a4db1c5c784482f905e1f8a935c01f04d93dbe0e882931edd46e627091b900c149a624f8578a4cf129c89852658cc20452931c0450f05498622f9200a4bf00ac887525d8e22433a92dc4991ec310947b0525981de4436094910ca4af17148824e1b8526386a748c6670d8e3a4292ace671fc5494e4148060a4a3106c29f84ad0905493e2e28434a49b153c0a69026a49717ac8db52498a7e157a923c49d08ce440a922c66104d9321e25a8c86a48717ac5784269893609a2838c11b20e1490613a826c888b116c222523f82c612d42c9c59f0a7e164a91ec4b500f5453601c80971e511afe0d391948d731afc24886b89f970abc8a64faf9f5e3f2a91dc71d1e09) (ReplayFast.packedGroup 6 0x114430a875b04c644723adc3170072411c6f6827908de01cc03a8011010204e4030829107f60ca48aa83c0888f199c93e440180720c5c8d884011b721d6c6e28a1d01d6371425784790502441413d85c51b3e096c84885ff22f20c840308145018a032c000842b088d28768238c368eb7100418b8039186a30c43ad8c73040603ec0818c35186200e40ab8ef51ae605f47528fd925791d6e20083170072411c23c8c3518620b0c1018c3d02ae3bd46b94401a3624afc20080eb027216940eec4050335076684881d9027243220ecc1dd0c36394c0ec8ba883bb109c0ee8020880311e401c8317208e095c1408401220a37bc6628cc9086210a409c84e509be018414883fb06520f2450e81fb03f21d6c0b28161046e08c40ea8e6c88033da420c85cf0b9a171c6f78de5189e314c327916f0cae150c40d81390802317a50ec4db143a2af40608ab70e360ccc2fe83490e6e1bbc2838536a57f055c09c8c5e880305940b0858d0b0a1a8c14b87b3080203c40cd4ba997523d0295ec2c518fd4aee6288c551fb146c618b91b1045e096c6f682791b864ae620282dca23b330c65f81571d4a44746ca51b1862e370c01c8139223e20dc6ca8e47257240bc07584051b8646c40cd502f8a9e04e423c904700e637b40078279024a0e2c8178060a5730c5c6e1815702724ae232bc6570a8a120a95ccdc3236210140cc52b7880a065295ac7130bf9448e2549122a55f41e470a51f98bfe1a826ddc4a5100d305e2d68dba974f0ddc1af46e5a3f23f645d385af0dae1b9439492ae97df11bc5e3842317de305a959c31b063a3cd2731c0231cc54ac6671845b24c63642957c4f70a6d4ab62d7814d03914aae0119272a553193c953c4b321254a96108873720e51b0625e86671e6a395440486250d814a8e19886d9134d04ce2a084e10266156a714c0fd1c514a867ec80fd00e94a7e7bc8ede9e6f076c79b4f4d89763d3294ec73706bd4a5e32a87d6a51b0e2c78f527d852209b2904c667241149d60b98ff2a4671c6c1985223a4760cc438b857aa3f3093c23c8fd9174e47de3948538a0ef025401c80ff20ed47263279098a307498c6f251759c7e498c724516f8c9e12bc241503782ae40da2cac15d0a8e16523cfc4050ef61e7a8a8c27f2391452605c800aa14f16cc8538604902f205c4195145903620544115109902643e64158732a1e712f4395872d21b30b0c8fb5047804611e482340b181620082865c1ff23b1095e01c8fb0848f095c123835ea1370f4477f441d8a861072848c6cb0c893e9613f8fa4a11311e493a507b82763dda831c0e50301401e8038616a07320ec30b4bd188be11645e84bc789762f1a817c32924f940ae19483c0a02f1d8c33b4c3d852230f27bec21117d13c56720845b1a3d3b8619080c89963001c0644c8f9a0a116c7034c898652018262bcdef18ae35ea63fc1df20a131ce16382c50a05317e20285a5033130f601c84bd0586199c101826d02f605f400881df1fb230f40394c41897a3102108c2490421316e05881249883096c6204c578c9e424a620c039004601cc12d8039187a0b143bbc6130eed30f608185031d4a440261bc27b1b3d308e3f087b2906f04f441b4c1f8a9e048260ec3e70301305e02284bb089e140428284510c2a008c12d87db00e602d40818ea510763d02605c57d22de15ea604c13f03312ffe1ff819897df00e40118f18861b082476d830c97d3003c86c4be5986247e45ea4be1827e2eb25e3c72d0e5e011422a4bb382e604825d6c147028a36ba5d5c099056a05e404549df8cc23b824cec72d08a91ec624f90ca839712140e547a9895e454a19fd11f19c50cf62539092867703bc7e0800101890cde36491b2821b151c0ae810c82df1984156826e81ef0c7c18d8122806f03dc24f8037062e05bc61b4317894e3fba01bc03701ee0c5c1458c08862f00dc18b80370516307a18bc28b18d503de5f08bc7051600de07b803717de308c18b8313251a2ffc24f8337187a2f9219bd28d175a2ffa0b7c317062601845d68c3d182d04560ed89a6806f04544ce85c517d22eac0c3899d0b8a045407b833f066e0c5c19e833b062a0c4420c89df252e207422f8459181609f400587a9006e1ec43d580f502de2ecc09a80c482df061c083817302de2adc50e871b1e09301e2a98f7c975726742e2811513be4a5c5d58c0a97d331ac94b85ed189d2ece2f68c0697574a042f68c1c93bf171462f90f30bda31024cec11517d2127c6118c09133a2eac030499d822a2fa46118c09093e26744ef8bab976609f418983112211277e24f8bab0cc21a4c3b689df0ed6269c00f8e8709463fba4efc54d22f6269e138908904d9267608a8be91846302424f8313062205342a789df04fa05144ce89a693bf2fa42a78c2302e6053408f801d093e277c2d7857d0af219f426d8499104212ec22c8c7e9813127c18b831318be2eb46048c3d826a426a5d6c14d0a9e05145d689a6984704546118c6b186f01849408c2e9847045460f83130622405c8e78c22983f473c60f4be9822a2f1c5f0d28d191209f41898311028a3e0a5e3d28d18e52ece330869293bf0454346875524ca4a3418983111912277c63941158d92045407b8bf701ee04545f48bb308be48a407b8115251a49945ff4bbf8026007c1034bb1890a12443494ba9891a))))) (q (q (q (ReplayFast.packedGroup 6 0xc9e18b80871c22076418b8087022e38441938dcd0b9e498c8828e12864f369c09c80450832498c7a68e130bfe193c259911f090635fc1938d05014a03bc774914302ae0a4c2008196864f498c70984b30c9e01147a686150bfe31c4636802304b642240be9006822f045c18b80871c0e384420c83271b9a173c7458457191e49cc01c8095001e3c4470990430c9e383c05c92751afd0c9e18b80871c22381c08b81e320ee323c682881d104200bc73c85cd0b8e01541b8832718d631bc20c84af22de47942668603047e1edc32b87a6864f0c5c0438e11022e381c83b8c8f1a0a086e2568806822f0c5c0438e11022e07661438060822f0c5c0438e110436384c3278117062e021c7088da708fa11e410d8e13064e193c0ec447d9c0e323c8968d0483b3008c823825b01d611f47c381d888fb411c07581392249086e18b80871c22086c13a82851e7a373210dc47d0586086a23ec317010e369c193c0290072323c7e08d04843712f404780a5062e021c23c84bd1e82055c6d38c7118da086c2408f231afe310461e421b862e021c6d38e1108f231c4636911f1afe310408bcdcd01db173c33a4087899e0a0410d8087008a0c5c20c80ed0c9e09ec88285c5064e0a4c08b4327978e011430b815702f205dc0b98f4d08da18543ad92a70d2e3064952835e81db133c18b8327010e086c0768281178e12ec022843f0d82331c7a6846d0c2a113c28285010f56185c14987d5057e417416d87d707e211f4240906b255a45d23ebc317010e2f1c30b84bb008a11b42278505198e20ec39b8293099e0a0416c8675045e171483947d58526331c6cb812f01560afc41d905d0e6e1f5426d84e1089616bc8ba47d585022084063805105b11eae0ab81731dea365a360d263010d1a960a68c1e89eb138429f915a81db12ec02280ed05260b0c27a8d20899f0c5c043821b24c601142678f4d0bfe392c25982930d331dec35245d184ce2aea267c61702ae05cc2e8421b810e0c9c18b80a522860a4c267821b09eb193c02281179e9a17fc08b421b862e0c9c04380a5099e0a048a1829304364a6c6e2421b864e021c052821a899f347c6e180ef1dd2055c09c92b68803160c353408788020c5c04384cf09ea390a267c4010d32116c40e85c70b9a39e411a88211cf61064267802f0c9e45bc8b091e5099a1cf439283f3062b0c547c444cf88b62084017841907e6133c40a860522211a660438317064e100469084f58c9e45840ebc76300c1021e04381d7062e1b0425e82c30cce1a64049815702e61d6c73d84f48eb73bd46bd46e5829a153c5d946c1864e199c16184bd062e03b434cc01724f9151639b838883af021c2008327062e075c2a282c3080200a400c8087097a1a5c193831708523e3c1c580611ea21b0422d86e509421a648ba46e5802a49d410892b08d830514140882100aa03047c145458586006425e84291f1e0e2c7a885450942347434ccf430a7a41aa2a2c01524ea338c108c54718d1075e04384bd064e0c5c108822f03ae39e434c41d7897a075a108c087097a0c5c108854508b61a6616184f58126055c0b984f48a8b0b0c1088777097a023c0438093034a06ac0b98157215e474c41084db062e106427a802f1cee01541f980c1017e07442a2831921e61b047db8f168a8b29841688a2089eb3bd46c843f3a2920152108c087097a0c9c18b81d7858603b6049815702e63bd46714087864e02947888087002e0b0c2234087810e0c5c193840101da116c6dc80ef02720b0c6dc84bd1e82055c95b40ed850233b409c8ced097a4a6c1498f4102ae317a05cc4ad2125021e2008317064e20742e38821014a106478880a51fbe12f40148041010e08bc12c805717ca33b45ec854522020842043c029002e00342e284bd041a13d402a80b9017e002c7c5802900aa03b402b8235047a3f046198c2f0642005c0f18281010e3cd40eb838b00c21f541f983c089eb005c006820d06423e341408ced0272018427a8f908a8b2f64752833e89eb0fec27a4401864e0c5c78a8d1f1c8210042a28e4a8bab09f40304545895e39ec6608cbd0832208426f84e523ca20742d987d70baa120c40585450f4d10067208e7b0d2e12b48544327862e10a401c8401012a03fc19384bb08de113c77492ab00ea14140ab817902e617441409263083a4aec03b8cc68ba33bd46ca4327880203fc04a8039062e0c9c23c8e6324e601d4007822f21d23da414084190ba2193c241827b0a7e287493a8dea8ba337bc2e78c8903f51076131824f08f203fc3724327880203fc04a81870072013418b8419197a330465f8cc31c8212b423c8e6324e601d46f6800f045e093c13182791e1e43ac79c808b1c96123c149883b019a458c27c875b0cae0c9c20e8d9524ea049472390b104ce4264030832f0d320ca4577441d8a8e424c34c82d70b220fc48f14327895a110c2248003000207d40f985d10b9610ac19380c701ea1eac20e87a68eb7049c097811f1b29100618b84010eb6370c9318dc517de30da3adc401157a1d6a5d4cea50c2d2af614092bf0c2e2ade149929a943b37bc2598c568eb7100423784bb0072114430a844f0a0a2f1c18b8cbf0eb6040c88f8d951d4a40e23adc317197e12ec2378039089e14145e3875b0c2e20ec131911f106e36548178e468eb70c5c01c846f0976) (ReplayFast.packedGroup 6 0x471c3ab87a6943b1b040768e8b1b3d2716360842f01da27143538dc4938b12cc4e249f7855a185a4e2c64f008a3d342ff91aa8d83480436089c51f9603b47458ce4938b1b04076918d19e51b0690086c08eb717143ad46c18d820b2c8c68dbb1d1603b46ce8fcb1b7d1dde02187768eb704e419d832120311b06900842f0d82463474580ed0eb60ab430b8fcb05123fd40ed826b0cd644f46d9814508da295a3add2631b411b06900842f0d820a1c13a80ed231a3cf46d946c1850e3a2c36088291ba91b069008e8b01da1a9c8c68da0885f10bc3608cd71d1633ec0ec875a8d8310bc076809d138a27dc0ec8bb30d81201e1f1838308211b060158057045e20742e28e8b0596313c6298be50d82201a4fbc0ed143a27dc61e8a1c93ef09546978275060e0c0c4fb8cfc885f44ec076842f24023342217d13b01da0b2c8c68dbb19b2344412a842f0b8a463407692011cc634ca688ce8b01da480469549f784aa3fd40ed849104d60f747468209040e18c489b49c5852627144fb8d1119ae399468a4d119a220a4c8d380ed1b7212c43e54d1181da34bc67ed12d1ab133563b183ff079127de4e289f722763f1466a4cd9a40234b24fbd13b138a463415788291abd2716076809d08da27dc67e8ced19b207644e24cd985be33644f54cfd93ee11b4076809d218628747e582ab1aca1e248f349f788da03b404e89f724021b1c89d80ed231a34ca66cc3ff00c1310e0b9812497a30c6c18e82728993052c09a8d9281db400c2648cd901da2f4467e845b204a310a67ecd2117aa2f640f44c439c8632ac65381e897a303b466c90030992409422f84591a362f445e781e881db34443278cd9099210647668c431cda03b47574ce1994e116c5ea4c438c9e400c2648e6d08be116404c8419254e310c149914317a2345c5e78cfd19c13b3666c900309920a14143806108b2117c8128cf899b3344466c4de986e63b3267ec5af2039336683c8e8b19b213248e68cfc99b33bbc66c8e8b1bde45b46f44eef89921064327881d0b9e4734757cdeb18a231542d7901d254e35ea688c8270991342e7958017057243cc0f4831b1e6933f662a8c5103d1336681284c898e716842604c078f923bba530c4b50905194e3b091c6899329847e584c91d5e2984603900319b231cc6fa86a719fa335c68a80610ec619e4328865300c2400c5eb928f0596399469b84df09ca0ca43d381fb07921edc10b836b048533f62648eaf14c2301c8018cd918e61a9c22d8d590056018420c81451f1531ce8018c0714c2132467d845b18e5336636384570b8a173c67d8c5518a2116c6f286110972419405b91670c8214041268735253d301e264845f08b2298475790030d4e33e42e7867b0ec6342a530ccd919fa132422b8c0714c234847578bb31ac933f666c8eaf1e2d3366264845f19fa400c8f08cd899fb3abc8828c07051213242548eaf08ae131c8e382550b8a193c3c6869f0bfe191c67ac7370e6a30aa603c4c91d5e3e3c67a8cfd0b9e400c6038d1099fb400c67e4cf59d5e01dc2648eaf1f1e3abc6478cf49f1f106422f8061191e37bc6b285cf0056018469b8f8b865207ec0fc8051000e40327c4c5fd0c8d3d060a2832914a13cce6f78f1783ae471a78ac0171e2d3abe142827509923abc78a4f17802201ba757cfcb1e2e115c21490031d5e495467c4f1788b6117c22b8fcb24aa379278ac28700c2132422f828720063444771c5a1237d33d68018cf49cdb193c8554e6b8dd61dba69ec60d0da534e612990309a6f05140304c578156002a5a9c72b0d712af60978d2889933a2c264828716a634dc55e8b5309920a1c7e58c5698e71a9c6f24b53a2762af60ec84c88e9f1cdc88944c98e9e3a2c40e85c51a722af469d918d1a7a31cc26284c90d8e11b405b8f330f360bec5a94abda39a2af2731c6c7016d2af60308d39157a405a69cc74f103a1714745809b059634e489d8cfb189e314c015805717ca1b0411788078d8e02dc4038de49a731d3c04d875a988328840304befa0f237aa3a7cc410e9e0a1c89d80608e9f34e462082cb22761d3c5f2900317dd1d3e6208d3920061b1c89d806122761d8c73183f10e9e08bc745916919f5398e0a283c910423a2c060842d19f5395e14483069a7334e46204d53a0f2347269cd0030eb744ec030876322761d6c510ca21202d323e327901699130a141438d369883310450e8c4119121b1c40e85cf231a34f2644cc411d1631cc23689f698e745b469c4c4198820a1c63986c700c20a1c62b4c73850e09d412a830700c20abc62bd18d1aa531068e68c3d957a405c03040b788da02da61bc5cf180f1d8c33d4bef9d1633ea5f2ce8b189e314c3608dee9767075c3ad48078962201a55ec64f1f9635923adcf330eb619da530c09b04a6395a360c4b7005601ec03e86c100a928863278fcb1a4128767458d3a902b301c09247d78c8a17fc2c047d588e247ca3d5c5f10e2e08223adc64d1f261f2a360c0cf07ae0a7c73546a78972184474845d18aee16362788ee2899f050426745838256057462f44cf8ec23eb223ec2731eca3e82200c26701150c9e8a78de4822f0c841044087862e021c70881d9064e045c18b80870832498c70984b31c22193c0228f4d0bfe426495384831c1e35fc29e85af02e6053430b812105261a9c2c1858d0ba1)) (q (ReplayFast.packedGroup 6 0xc2622c8af0846720740f383f283b33104119830920fe37b40ec864f0ca637ac7c391b68613025c67784af23163392119c309046633be22e8af1895e1312119cc41046633bc6798af11b82348e20d91c899e713bc6958f171b8533be1428af1a0fe370a2f3c09305ce0232119cc410612179c0778139005e01840aa823305060ca458082e11f82115c60b80cb000e136c0fc85c5086a10ec242800d0126055c1ff81948bcf0184277802f050603bc1948fc1182e115c00385e715e10c26620830920fe33ba678c38b02dd33be67984af012e33c432782851a2240f46774d11895e462a678ccf1240e348a679c4af012e32148c58cf0861331046798d11012e33cc68f83091a5b136c695c49d08e6440a688c4ef012e347c239924299e7106c6798c8588e63212679c0970c9e426468e4c9987160f1a642c2850c9e13bc7c38af09883025c6208cf71bbe26546cd4c41988220a40544c41895e025c689918b19d1265622e912c84771cdc62040a9815208ec4ca845b136e41e46e04995812e347427083099a3a49ec676423b81523214184845b005e08ec20fcfc11b850c2604b8d1f0477127c03086c90506298c4ef81d10b8a2a22054c23b190a38e404b8d131b6a1b24017841b01de04e4054912d08ae014c117900d000e36d409c806102aa0a0c1948a891602171417a864b241a097e1ff8a6e8477321471c86c9055a05bc145830907ba0c1c12f8410846701840aa8329135247ec4ca40a980c2155409c80ef19320a0c1948053182e032c119823b000e02b405481f90e0e139c1ff87fd032a47141e041d583aa107a642ccf3190933f63b0867299e7025c85d8cfb19bb116c1934b01941e47ec528442f8e2e0cd204bc42f012d0f66012847524e5025e1ec8097007239c21ecd14d07b22c0471d914d07b2473c6db8039012e0ab4045815702e63bd46c74cd98842009478c416f851605ba668c8d303de237a644c6eb0ee1305e09d832901892c068018097007239c458083d9182e32160308ddf050a323a60bc09716020f6401c8e7117c2473c6478da897c30a1c1428dd29603025c01c8e7107b232148f54a89865207e2531c2ad2181171e01185c6948b47ec03a47b9825e361a371c5af17291736247808902490f6623c83d88b6f17347d543d9a0060ab421485b7064e025c01c808f0922022c130807501f6040c7398e69229a01341658079190a2f4413986e3065e469485883e706be0604109811314e22a645318a4506ca0f64151915d04851b8e394872d0dae1b8c7c445b7812e3d2c15685b68b9b1b8475e45b78b6e025c22b826100ea03ec6428e73200639a401c914d011e022c2518485091e12443dc86bf060609cc1f38181072a044c3eb82750b3217342638d368faf123c24290211e7615f22e6c4570b3214842bf87551d922a2426380610b9a0ffc6e145cd9e66173c33d45b7990a025c22b826100ea400c7348039229a0554156808f0116128c2db86bf0b620c0c13a85cd0fae370c41b8e468faf018479985cf0cea19ec32787671c91173622c87d70b9a36f23ebd207182e26ba2e6c4590b9a173c6ce47b984c201d435f830a8b9b11646de91051b7d16de69b8bad17c2050422c8e248b0305140978cdc89b3094c01181db205a34e2216c4e909b1085621682150b6e17343dc82610d921f5c40e85c520f244ec6e084790c8a17fc2c08e3f0b4a0a2c58047d784c21b2413a90792276370440e85c50d1a11e432285ff0b0238fc8a78e490b623b742d2877b16f90c36147830c8f731f5c10a45cda00610b610a86c9103a17148e6842d0f72354a216c42d0b6f473440e85c5042a1b243dc85cc809f07cc000804f018916b64ee87ab21c90c3636482550bda0c3419b4215842a16b419385b72276370c639c13900c20ffc2d28163033116de80182148b5b0c9c6b18327200634c42db85ad098510b619382cb08590856639832708320b2c410881d0e0e44ec10a8d1e885b208440e870708320856216802b22d20dc41f981e7042931ce19391cd1ac5313e7fe89a6960311bc2d88b009883394c3214c3d85161a425f2c14b17671d947ad47d78fae20722dbc4a9094a359c8a78d5c842b08542db90de974f077c1394a1d8eca15824e2c471089d1f063e082a48faf171436487b9893e277a3adc6c92115178e2e28d388b9b41e46b04327864e1d6c01643279d1600b42f185cd064e453479945cda40200b4193914d0f710c9e745802d08f2271436385cd005a098440e85c5064e1f5c69d49c58b9a3a2c2f18f328b9b48042e645e3805a0a1c4e285e3094631cc03049c5850e018489d8c888f7303b47458da1231a367a3add2291a711b0639687290c9117360768e8b1a5644ec6cf45c786320c74103442f84a639a404b8d390c6210ba2a1c6c7055e0c1a217c2ad1cad0cee126912a864b0c645d3421b855e3cd202dc2af1e8d01561448ff51f1a1244049402d805a1b044e28e8b188233ea016c055005a09543ad881c805b3a2c360842f059600b46f7821b230500b602a8e8b0d820b2c6278c5300c220742e385cd0832193c09f84b30906195c2a1881b0f7203bc7e0833b00b600b4192823e938b1b040ec4055943a3f2c50e81e30d8203b44e28db903b2371401780ed186630bc1658419103a20842e685c722de47942668e7700aa180c1b8823f0f6e) (ReplayFast.packedGroup 6 0x320c818d1cf1b61320e5ef8d5108b2389c8a78e31053a00fc22b84ab01fe411c6ec8e93202608bc6c491d100e638bc641800f02ae3fca817c45f2006343a816c061010e4a2c6a8501988ba12b42a38f270b12454a803c41b22dd183e04a860e9fe3116489d4fb588ea22527d6c46b007e096c2f98f1d250e472c24290569f5711e49494c8f8bba323a797c7ed0d8e3cbc00690551f4b19945744fa19442021a7c9c45f20f13e1e25e8f86977b1fb40068bbc8b2f165c6574f8f8a12465a7c6c64f22c13e2e248868a9f130fc47894f879e22199c16180170032126404890711e693d660ed8c4e9e9712dc6414f47801e41a279fc4e122bd3cf60a3855c9e671ac41f687849b9f2f6c6e74f2b802e00440384e8d9d1a47aa777c3df07d60732766ce9d1d9a3af63c98ebc9d9b1e2c5b54ebd8f322e8a759c78b0f222d8a757c2e506fe43b2746c28505023722739c0ff0b5e1a947f9814d001e3b940e380731ce30f747ac4e6d9d721a2a734c5070a6913d60a484f49cc70ffc0cd4e57810e027a267c281207a12042674e25812e08526dfc0cf1b7b47148d44dbb865643d41204db78e4a16cc8a24d399a7209f413c8dd29a7337c41418dc894a7072c35e43a794a60e9c69c8a6d073629ba69cc3ad074229ea06ec0db01ba0232679c65d0b85333e161904e999b023c1f5808c9967008c8858072995f17e4013820a81c7008c1058379048e3fdc05840b589ae038c05a4c93805648f2640c07f192d31761f18c5987ba1d4a626c31d06360a241354c3f804e09540e24c3b808a12ec2284c2d88da18443244c0188be46325f8c14d19e52f9e18e83190bda32025f1c42b01912f7e04b808697bb12ac3e54bbd893a2ef25e7c47311292f062398438977b17ac2348438809f000c02749f38526265e3308bd08b770a4c95945a985922f4203fc34f06860d442dd82cb13e601fc04385a91876327c2108d11014a2f7c5de8f19004e316413281050472265a5dec9f30b5201fc2dd82cb010e327c6888bdf187601144ca8cae8b5316ec16589f300fe021c18e831905022f3c2d48d11188e008c12d820d0b8a44140c88ca08b5347342dd82cb014a0a044f9807f010e115c2d48423008a450c25d84511e320a4c2ff82d9224606446268027194116a622b8bf10b52473c61645a9979e129441484c717822ef42d48fe517b92f3e5f38bcf1052473c5de4bcf97c601fc2dd82cb17ce02948a181e3050230b45e792b897e316ec16589f300fe021c69c916d19252f9e03f81910b760b2c4f9807f010e3444614926f19412f8e2dd8281059627cc03f808705262f8c688929b18512f8e2dd82931d2608e40f182cb13e601fc0438bbd17960b0c62684a9240e32145ee4191863a0c6c316407f80fe473c5f3407f80fe0a4c4f985bb063a0c6c14e819105023cd45e88c3f0c9a122c24b84ab063e19d433b913b240e131c3aa8ccd0b3215dc2778ca11fe2117c2e78cb317c61f6c62e4191863a0c6c79a8cce80ff27cc2dd82cb13ca09d40c88c3b00fe30020c8c19123c22f9a0c8c5bb0596279413a807f1f4a2fc203fc4ab00fe0b6c0c884c69b4312f41018f3f0121367635a86489b1f12742f5868a93e7361c4f985bb063a0c6c3308ab704e5361e13a8d5f863a0c6c8ac49f3984a16ec1fe85bb184a09f418e831b0cc23e1413949e5869e0d3418e831b04d609c433382c893b327644f283a513e531365f1823918b92f3e5e78239189916ee8e785ba9aa7116410a4c399ea6049210dc31d0636086a610c31d06360a2c8ac46f38512171a373c2931e69071618e8319038916ee2dd8be7069a0d4418d831f030a404c6018125023a153c0aa45c784a6171a2ddcc21239e025c5de85bb1852117c18e83270dcd16ee04b8bbd0b76011437945bb812e2ef42dd86f3905230b22ddc0970976119c8cb845124c630fc2dd91be8dcf298c61d45bb8de21bcc37383510b32166c2dd8c389a7334cc5e5845d192534ce22f8eb29a6316c42994c21a39e3082688c03919b133f654783a514f533ce2a780f699d3127c7da876d0d19323e2f487b098830d1c1a98410982f16c429d4a2188be0c9a3d5c2e10c2d19ce1438c8e8b77108424d91b709de17bc30f844b020a0d0c7ed86f50e8615da20fd1cf083d158660b842d800e2a2220fc061050e3c5a19bc50101510cb619685f104110c262f4917e8477418400541d9891e15fa054c0b3085901561bd9222805b0c24054843f0d2e025c02a802d19da076411d8d1f012e01841438a208477095411d41d9812e347427083371a3e025c68e81390ec2076219bc139051e0cdc3aa81d98b561582016c05501520c2404b845b005e00b484a841e80ab02a4184809700aa2eec689405581520c243d581d9188233a42dd80550b8a075c339405581de095402a4cef8fbe426a02ac139055a449402a4ce995e238e2620c45721a107662dd813901de1eac18480a903b2310467485c50be633f471b4ce98836193c22b8ce9213238da674c255004e10ec26d80cb0642082413a8f16988302a41848bbb1c711eae89685bb81520c245dd8db484770a3c2f686c9066e127c10487ab1db616ec19883050cba08ea184c309188133967ed912098833444054809719de2eec6744af18be646da0ecd0950153025c0ec80a90612367c4db8cfa8153076421480a903b2))) (q (q (ReplayFast.packedGroup 6 0x2a9c3c58aa884532ab43c58aae834f1e5c556406989b20dec6f9837b06621b6403484d9038210240d381b31cb214641c24069824e37dc03482270452136431886bf17d209ac175923b1b8e40c41374be9823a2fa48fd426b86f6089c03486d705d637dc7d78409064a077c13546d78dae0cc2034c22906f648cc0344307890e124c2bc422984aa47ea034c4d900d214bc32140699bee13641bd8229060e06f403481049bef049c6fb81c100aa089c26c845705ea0b7c6fb81a71bf61ee60a281470f7137ee093923b0d4a0484247848923f6024410283b3042a051469f4df789b20dec6f9c4790209371e29584d89b47085c6f44d7d8c36191a26cc4d905d60bdc1138f5f23f534fe0a38e1c89b313648fd4cff9fae01824fec24d0c951366782871113fa0dec0de82f509b204124fec2550c9619241028229060d26ee50289fd0b1e26ea550c5ed0c952a7654e8fc30c1d2a763b287631c79290639583e3064908a61ef872d04520c9251fc78b15b928f600f8272844f47ec1ee822723290e161c28a3d153a163c5544a3d8b1616245504385947e28f42c38a408563010c158808a848b1d1c8a342278366069c0de81c107ba089c1448f98844f0f741bd83310dae1c6c18c8f7d034e06cc1bd83310e360f7436b83250db2451c12287110dba3b6c0e0805524760c6408f848f0912125c7ee86931d3e0e14114822719fe14c422b8ab91a7e10746a7c2810c1d34fe13e8287255e380a67fc51908a2141a122c24505522fa474f8497023d1f0e1bd8331020a1c6c917438587ba0ddc18c872b21620c940ef91851f4d019e1c291ad00ce47f2261c7e10f8510766a78df1083a33fc8488da31b8e37dc03084a7249a35f480985471a7e130c6f990191d99371e20e8cff1b8e37cc256901d00c1371e030853f0986484469f44c3a122368c2618ee902ae05cc7938d7c9a9f107467f8ebd00c1227e07f889e883b10748488da30986318e07f8d4e883b096c23c90992122368c261841d004a3b9a20ec4c32122368c030841d1be6318c69f8ee902ae05cc77a8d7c98c737c46e390911b46130c6308df718c6183c1488dcf0b9e273431989ca98c314fc2cd8f3e883b37c4030841d1fe234fa20ec0611be23d6c6fb8087093e10742618f86883b018426190992122368c6f8845918c237ec045817902ee10726fdcdfb2122368c91685a10ef641e45be85af1bed426601f80391a7e37cc2588fef00c142468e780609eb7116483c44c3898637dc8e880609ce71d847ad44c389863f4473944c399fe01842618ebd1be139ce6f880611ce637cc8488459012a44ec69f4e739be201842538e732316368a739c03f012a03fc69f8e730c1e453c8238dfb1b8e373c03b44c39fa2018467f809f0b42130c8f7845d1be613bc7f291d7236e491c6fd85c50c1e373c88244c3894e115c26150919be211649008da29ce739cc8488df29ce710a49458cff18c6473c6d14c6388da318c6308e73202635f2848cfc51a1a37c2839c6230a751546330828d13ba076c34786910bee179462787471ec21bd42a884989fbf058c7a540dd897a00e47ef806f00e2333406e921ea0d73b0c35c5069855e3e6a830c7491e15415e2ce915ea0ab0ca40fd503f84420b2281cc71d041d3a5674a82a29d0b12f474250318916435a070cec307de05fc0c28fb901c2048a4d3c66104dd1d463a889a6a05f1b6437485fca05b036c0c04fff8ed619f43b6925a9f4b05cc79c4f4d87c2103a766c45d09853af625392889d6703fc8714e73807e0cdc2d780ff0a9e05340b8849f1ce6421c873857d02ea1074278876b00e61bd4008860d19e53a9e0ab91189d3b14fc25a906a822b198408a4e3184e638be00d81249c4f01d4038803d0a05387e2458fa48177001c05d4df9858e080a6ecc217059a3a9a3e8c3790fa136c618c837906bd2c9e0ff920c960b0eec1d48b269607070c2064abb872a11f255ccab916062aec2c78b0695732c1455c8587157d2c162c4858b16092ca61cd83b5075a2ca26c4cd511d3a3af45b6446b804a11ac01f80729aa31de47664d0f8f263aca3bbc1870059092612487768173106c05c4c7f857a31fa5f3c4b7207d071601381c4865b008c5f340a98a9602a212cc25906590cde2a88336906334444184cd3808a3d32618c07f186132fe18b8cbe991b12c47ff48d1892e2342307c60f00c1320e3a48498941b08e40fa800300a5183e3079030932b05cc04c8ee88c1f183c8e88e2e8c1f320c70f849b132a28346a8860f1a1e119c2d784ef1fca439c6ec8d890a8e3c9c0ab8ee90c2e026414990b51bf128366418e1f093616bc27790e7202636224cace27141a36c464689951a1d32366d884a51906387c7e892071c5d322e2f98f06941b389c6698e2f1906387c8168d0f004a323464583d91aa200d48018df9230e284c1498e311e4219a4333838b141a36241ca8e8315d23c1c2428ec31df940b6252901d88ba44c2669ce27094a320c70f901d1a1e1174017847319a540766418fd11c3d320e80e8db119064984687501d9906343c22f902d042a3234645901d03d238c280ecc831a1e117c80e92671c5d40766418d0f08be12a42618c831a1e40b422f8215013232346458599203a36242a38f2724a6055c7748e2699072f7c6a8913b17be35442558c831bf240bc8c58db09907) (ReplayFast.packedGroup 6 0x3a4c1498d73014a20a48a18d7084a709742558d7904a63a2c23b8d6e895709748a78d7122da35ca12ec45704a635e48a78d7104ba35bc22c8d7284bb35cc22b82531af2453c6b884a51fa20974263425384a635bc6b99105237e1714798825d8b3635d2129c07704f635aa03bcd7304ba336c1298d690f0a35bc71284591ae2453c6bc87c3095601dc6bb44ab8f0a35bc3e184ab1aea094c6b486c9093e0a2c4ef85e91ada053c19a8f408f87094c42e8d688f0b097466d8fd11aea097466d8d73012e4844692425384a62eec6b7425384ba336c04b825300461e146b8803f08de445407d828903b61f0c7ae478584ba336c04b8d531ae512ae6308d7284bb12ac6b7878504ba35d23c2c4ab1ade3e4c6b9425d9ae6117c10a881d0b8a09746bb86c9180a300c8c68d79097a196c3ba8f2c8957097483f8d7684bb35cc12e8d2509561f2c1498bb9144235bc6028c03175e35c49428d69050a46dc7978784977335cc4cbd1d11ae909766b98a211ade09746ba8997061f11cc8eb830f1af109766b98a211ade09746bc802d1ae24a146428d6884bb35cc5108d6f175e09746b84baf905235ca4cbc8291ae121761418d6c8fe3395479a4785a4ae35e202ec05d01491cf637e84cb10351bce38283b106550df61be871118564832378c56b0b611b9e06980f481cf06e40aa40d981ce45f202ac0d900a91b7e8308edd0d210c3e254920e807b0c3c01e803b25410c3e0378071049e03f210dc31b03aa0c3c5f9821b17e2404c608430f83aa0c6c63c81d506362b2c04c830f06521e14623430f838a0c644f0421b8636075464e8c7903aa0c6c1878c9f0ece2b2c14391c7043513362e28430864f116c10a41d583aa2174565431d88b646d2187cc211595075603f81d517aa2b2c4cb8c31064e115c22d8ca7061e1b9c663430fa3ae497c5fc41d597ea2b2a03fc31b0de21b7c5658c210de617f45dc8cbf063a193c20c8697012e01340e2834f061e0854076845700fe2ebc5fc8c51179612dc2e782610862191424185ff0c3619e426681d5087e1c0c39e881b0fe211925dcc31b13cb0c5c64b421b8436328218ec31d13e5265e18d8acb01da325a18ec21b15950c6e565831d063521766108cbe867b136c783431d812e400c03f8c3117f2265c887431b9596310c4f2807f01320c7418d8c2517720ab4139864d038a217419e4bb9977201fc812882918292796610821b197e331c3738bed13ca306418e831b055a40941398ca70c9a02e2621cc43062e2f545fc84b506360c7c3e58c9302ae0a4c092849717a1310e18b8c42988b06dc5b54c4397f2404c60c4c3f8eaa3d3a612c09913cb05cc82c831b063e310a3c2c2ad1899171e0d7808c838b171c3c281c504ea279436547859b0e07122e3cc21197e171c3c281c497970a146284785850a0a1c62245c7838a09d418e83190b8e1b2461f8255197e081c104800d0c6218743c28bd517962fd6076807e8f0b0c5c13a831d0636325c193845b04e21e146534455897601148cb862508a92fb604c86e7883e30c20e2c3170dce07146108f17197d1b9e37389f3862e331a4f4c2191b7507160e2862713e618f44f449f3862e31b43738cc7038a08bc8ef8bf893d31b9c18b8cc7038a08bc1a783431876329c4f48bd504ca27cc7f28895196e348c65f49f39cf2325a4f4cc6d13d227cc16c4ac98d0a1e2c49c41c5862e07124cbc02919b11e162488450838b2b2c56486e70636331c3c28bd5047231440e28c97132e2774043499797aa42945fc47858dce2b2c4cb8bf913d20cb4628834d0dda1e14663834d06860c64207806107fa0ca43bd8b34932f1b9c1a7834d00f20b244cb86ca95970c5c6364ac98dce1b2c18b8c6d069a0d0c18d83191abe103c030868507fa2b2456583a515a52fae1fe840518492f764328bb58f2621824f2c19113c927a65ef8d11192d1b9e3638bf5032227a45ea8bf9005612d418e831b0dce01f24f4c9e923c22fb24f4c31d06363cd414989e923c22ed24f4cebd05b208bc11c8bdd17e607145f549e393c60e644f44bf5a29e0c7418d8f3503220a4c7738f5323c22fd27a9c4a51fdd3b9e6538e6517f13b361f780e51cb21bac2834e3d8fda003423490650916199421b843909a240521ebc3d7019e3b02417c82f0e6538762128421090e15f427b41a79546069c5554e038ea63d8254dc5ed0d9529ae3c58a6a937726ec37c8a9a9bf729343c58a4e9bef0f7c17484149be70f7c17584149b8f0dcc3994b858dfa1be45c2438d87a20e32529c65b14a52fa60528bdf01411fe61f083df14711b46419882d101e1fe42ec86d109cd2ad62e78e109567021c701405d8142017404949bd937a291a1c7c487092a1a4a1bdc1c1082901a61e9838e80ab01a402a837b1d312a9e44b8020954b22340104a41891a481251cc039011527fe2f68642937b293c2c58a3893771bf43818ab0864b0dcc6ec4227859a368a02ac055064a0f845208069082606cc0de81c1044d26e63cb878d156526be0308d0908ba38624d1c01b04e514662a78576844f26bc4d1858b1369015602a806903b30704209411d890a076202ac127064a0f8428c822700aa0474090801b1ea5015609380550f711b5e4dd86d7137a161c4dc46d78b12162c4ff432586f60c9228cc37b07be0c9636b832489b31e4455a426b954a)) (q (ReplayFast.packedGroup 6 0x3ebe464837f12693eb60dc88609f4f1e643cd89709f4321f43cc88709f27125400f8f5ba1da3d6c2074f7d803212347afc08f0356024a7adc3dd04e53a661a38e989e9f23343c788ce9e8b070c42f4f418e561d047b046f386c61bca79dc94912961e2c4a64f3191f623aa797cf2f11993cb679689849e5f22f43cc88ca9e5b260c3cc89329e2f24a44a487991295328e4c689890f2624d261ec6c9092a10842468c3d0e5645ac6518f0d8ef62632784c2f510bd3bee24984870a4e14b42bb4c5d892a124c1c18c5d08213b9e4c589890f3224d2759c09d10bd39be759896e987b1b2424a84871cde30f275ec863037225ca759c98b0f2e2622737c421059632047374e9f931a1e4c4c44e93920e1e544884c8184363202737ce6f1cef125400f828b04e139be3648487084a1d1c77589de9c5726343c7898a9c4b014443f4db386fe0b926d7c01f0026006400e92208447088c30d4d998e2e08326c5c0c31255361e38e83349af344a449543a987520e6c1cf88e48753235c1d489389aef35dc46b83a1120135de1cd839911a523566bb88d5077624926bbc3a1074a23926bac00703e535ce06088788a8b41742a24d6d892635b26b8d25d041935be4458913075624e267ec3491df529fe67e8399076229fa644c6dd191135b624f876b20dd35ae2d785769ad300d487f431f863e02cc8ea45318e5214c26a9c5af0139268e4d181229a4f0ab43f64d258502477a223c2c1088d348e3a08fd299cf15d48414caf86fe0bf440f4c2986ee2eb617590ec96ef086c0ea831b185123ee47e879911f502c609c8bac807700ec0584b7587c20f7c0484ac38dfa1cca54cc0cf079e3b02515c37118250b961ef82e5082927e64fc8a2a859b1c140f5832b21ea0b32515ccaf082527e66738a2b13f206ac56181c316fa06dc54c8589017e2ddc2868b7499cf14b45be851b0d7e2ddc2c48ac297032e045be879d16ad336e207828b1e1110360d98e6e85df0dfc177840c99b315c476b4caf96fe0c044fc42cd859a48d2650c4751e39327e0db81ab070932760e191889923110468b4c85a1f6024a636c051188527a60f7805113d1313e060888e989b030c05f886e910b221444381ef112d311e05e889a98871c240f78dba9873006c79a46af837a39ba343c3011d363b0c8f4874b0d621abc3438f44984f0f5c87c46878d0e3c82612c377081d305624e843698230f3410b836b21ed303e32d86c30d6d28762d58a1c8bb731fc84445d78bae1b3c2ed4b119c5609ca57dcafb1621303639791f6980b3f2c85e808697e72f2c74245818a9a1d0c2bf412f97e604bc2c04c0397222e4c3cc8b5e825f05140978060807b03fc23c85af1d66073c1f0803c97eb318c0bb9270825f1ee4097814517ea3f446c04c0189b613325facfc51b06453c7718d8a97e7165c69b4bed8e5e1cb422645978f7204e40978057028a049c5f98bed1b02117c2cb913b1a4d2fce0a2812f1d7a492c6c04bed981a303c8138b9b8a96153480a91b697332e645cd879916c92c3e362913895fb3c241d34afb961e2bf43c58afa961f1e4c3c78b0e96232c4c57f879916212f2e2a5848f191d2ee61ee83df1e692ebe1bb837f0419298627b85f1207128863428934941b17b434549ad83be0aec92249978e863cea42ec21d0d3a3bc2418c21705a208fa3f6c09924ea05cc00a808a8fab0ff413b82da8f8714fc53046998d8e098404d8fed00791a3626d924e8c330a048824471807e11c403945979f42183a255cc4f0d21129604a883085570e4c1558c38861f1cfc03442698be611cc78640e3850209f4071860e84bb02cc40a42218a02465a071c27d04f2038c2f68d9881c709d413c827d04ba357c33082cb1b5e36646138e9f03b627741f282690d260e3c346849d00c236a4187820b041e0de411080e3254508861108ce710521b0c3138dab19a60b22228c71706610c3e0118f9319cd09a60ed82691b5236bc187820f004646e4673430f93ba1d1c76242698cc2076c44a849d0b2d097624f825d0cc21a4c3b68da91b32009c0ed8caf2002083a12ec49f0cc2357c349868f0ed61db46cc8c271ec23a7c0ed89dd189e0e4c2a78e8704ba339c01180e3041d09763598db31802018203bc0870145015e02b80771ad609f46b64253896a0a7434c415180921864228405782a235c46b984a500ae324466d405780ae35a40a88d7104a635bc23b8fe51ae635d4252920e84a705446b88fc51ae505460a880571ad2094c69290b917be3eb46b7425382a2015c6b4802304b61f5403b80790141054666d815100ee35ac02b8d691ae6094c12e845f1ade17cc8db82691aea35e418790a51a4909768c6913b1af2475c692425380ee35cc22b8469227635bc0438d2482a3336c03b8d73014a11b402b8d6904a630146018151231a35e425c904c82a305447d789ac84a7115c22f88951add015e6b9825d1af2094c6bb80571ae212ac22e845919b634346b744ab84a635dc12e8d7900ae45b46b8405780ee35ac5de914f0f0635bc66d80290472117c02b425d9dc635ca129c0771ad6094c66d823904ba35e42558e8b00ae39dc6b780290fda35c2255c25d1af201dc6b5825319b608e42558d6f0b9e10c43c2ca0d018207ea255ccdb1ae609a622b88291ae2274c0068269132d097603b8d6b04a6336c11c90a51a4a) (q (ReplayFast.packedGroup 6 0x18d461e837d0672092c5108931045e108400f80130416235c0f68dc8849718d419c822f187a108400f801304961a141058dc924622f2666881eb03da2422125cc3d082618d419c822f1f2610842118dfd0706190c2ff8bd11a02092c6ff4635884230f46338c65092a007c2128eeb0c6a1a247fe4635884230f46328c67084a3bac2118dfd06fa0ce431a8bc9127224d4317861d1bfe24dc796845d0df208647674c7d8882144c4964bc9987a0ce4117842111d2115c2118dfd092a124c00980191bfe1174680807100e60e04357881f18b118d62f4837d092a109c00f842511ee18d45e4862f0d063f1479d4bc986fa23dc4a38635884230f421285e9084e18d4318898913161e2c4c683e31d5a3094490890b074a37c247bc929101618d477348e9884237fc21084231bfa117447448f190163b9c31a8946901718c43178f1686fb10842118c3d06fa37f46ff8829067208bc210837d187a202c474cbd11a01202e2108c3d06fa36946f845d39c4a252a1bec42107fa10146d4833905a60df4336880b1c5631f485a86390c4618bc2e9886d90da264c3ca897290db1e6c3c789748ba721b40d685d290db218c3c788648ba70fd4202836b045e108400980190ba6218c4c9894b130a22d40df8723043221fc0398051019e2f2487745d387ea0dac1178421002600643c78865129a261c4bf88b7037e1c9410c87010b66220403985d300a2033c4068bc90f65202e19c837d07e208bc24a8493090e109c2108013084a006400e880b0d163b9c4c5885f0bd218d43cd8ead128e25bc49081b9035a06fc44c811f116221ec039810900a2337a405c33907fa0df4117842108461b0c710863910161e6c4a58bd1135d202e1be83390d860b44405922d11f9202e19c837d0d863884317862307ea0ff4168866d10da23cc4b6896b1e661c042d9874d0ba6246c91c880a90db0df419c86c31c4218bc3118639038a1cac1fa83fd05a20dac61e8427084a3a7c388852d1ec23ab4289851f0e7248b4474886d11de23dc47a88f10626034c38184cb0e4a466274fc22f0842004c00c87d11d3e01c44344e9f845e10840098019037e01cc4344e2185a20fc464ad22d1e6131e63cd879d131d247e7d3898f0f3a25ca1bec339187a10841be891f06321c5c63c8f610e821d1c64a82d31be20e6c4918793124d325663e88e30d0a262263ec79320de239a63ccc6707fa31f248fc339045e1f4461e8421123e21a46f884051b522f4600980191d6d247e19c822f0fa20df461e842107fa3724194890d0f26244448589198d863b721bec37d063241644ee920c86fb1c2c3948339045e30f421087d106fa14a423c89e51ec221a43a083fd209a3a4a1bec339045e1f4461e90ab0842004c00c837d0a5a01cc434842107fa37fc6808dc908ba0ca448148699be2342411c8dd28fa3007c00985ed04190df63858729067208bc61e8421002600644f28f6120b21d0474987d112360df41cc80731be203fc80047d188421e54493898d07321a146f882d311cd0df621084231282246c1cc89ae867330f42108bd11e9e0ce43e887290e160df4434851f0a1a148c4f28f6120b21d047498919192a231248cc421091a18ec3158c0f12323c34710486986fa21a4460863b12ad0df690685ed123e42a41be491f964e3f4a434c72921561c2c21088690c7618fc315891f1ec21d044c6894713021e54220896f0a26258a48fcc6507fa31e248cc3992156245448f8441123121a645d8c95118a14b40608868992b1e544649141119d1f467a78bd124561f424c1c51d12ad1f4674f83391e9e2f4461e866d0926121c2138421091a108c7eb81c50d861a14729901d1196238c4c189910c7a1e544a48971192a3ffc855844112ca1454284887d12b203044868ec50fa21d1c12d8ff11245325621084230e5e32542208964a03b0dbc3c9897f130e1bec2d991929faf1254243868f20de262274fc3391e9e1a0474f8f4f0d1217a424a8427003e10947e2cead04e10ce67a78bd11f8a12542438425117a3f5c7e983390e5645043a0868f1abe3baa19cc9370cda24ec49a87910d0218f4313892f126224a449986fb0b66174c405880d102620b437d873306720dd48e08871088214544964fd79f8a28847a7cbd11f8a3d3c7eb901d1dce1b0c84d922d1591426e7a7901d1fae426c83790b593221e3c4c7509b97a23d3c7e2901d21363b9a855c421084637f41fe8e189e9f2f447e288bd1e9e232484dc6c324592f467e28bd1117a125400f826d04e6426c854c6851191426e7a78e551192426636190d4a0b31ca424a8487084e12343a38fc90ee52f4624a8427003e12345e8827320b21ca431d8637203a41243a38772a0b3125400f827304da3f1482c8ac91caa43543618934959324dc49d8ac91269416624a801f04da4164837899113121e3c342898ea0df1e643c989930d0a263282cc495003e3b0c139504d8652372281cc7990f1e10f44c85031927224dc3c5843d1275407624a84870c7618dc34550199b4a37c4800c4051b5136961fe83ff1b493fc61cd89ae9fdb218c7eec79910c13f1661e8495003e3f141bf8f5a9faf125424386910c660e3a7e9c495090e18ec31b868e9f8b30f47c98fc5187a0ddc46484210d0a22e45df8d389f8b233446486c31f8a232c3c591e9119d3f1661e83831f25) (ReplayFast.packedGroup 6 0x313c296859d12e5313e2108425189e316638784f6989f21fc060895a935f109c21089ae98972ebc00f801324ba30f41064c49818221fa61ec63b13152ebe317898a935f1c342fe48e18b6617622cbc24b082d0ce621384210bfa18dc5df415b807a092c445815b0672226c2cb879b0f2a227445088898e16452a2cbc597110e0ce492e889a8b2f224c19c889b02b61084212859710ce222444e870b09ee313a444c15b1107092c2108a9c8b2f0ce4296889a8673056c01e888b04961e643ce8793113a224c450914b0e2a1c5c44788870182219c2d88893037e21020adc03d1116124c2108019091a007419c859711361e743c98893114222642b4872b228239843a081c5111e024c08f88831ec2395438b8889110e0e646c08d4d0182056c4338841037e36a22cbc03d11160ce4125859711261e5469188a08b2f00f444583390ad214b4447886724ba030444343398926121c2be889d0afe1e6428f889a807b0ce44708f45007903a64c4898d0f16262a01ec339007a165c0748baf135e25bc4c685750f1a262a5d7c3390496108420b8a9d131526be470803d0b2e06cc19c925d1591165e19c88e1007a06cc1258e6f082e15d476d8ac881d347a44708f030596086c1258d2307060f8c243803d036e06cc0d08493084203a42868577153a218a074c72b003e006400e80e905660d7c1269050877b1e444c4403d91c20ce41258493090e0ef420b85790e2a1dc43a0803d035625bc4c6858b116100f600e8493077a092c24384170af21c543b8874702460ce421086ed0dc23b6c4708013007a22644858921074601842cb8d08877b0ce424984871cde15f492e84211132262c48583bd1a7d239e249870f1c39238624a801f11c209b419c841305d2217a470c41306723c22434c01f00261c4c6cc482983e2060a2ebc255177d117600f8fe286730ce42e384128673117419c838305ee3e4a22ec495003e117419c801f07061254876826c8673175c125842110523df419c82eb07be3abc8768377177e3a3447188dd0f2221a435888e69053175c24a801f08ba20a2434c7910f2e239c75188e49053175c125842100263a644148eaf21da4a641bb86b11eba3a3442488e311ce070c3c888dc9053175c24a926a8baf092c17b86cb0bae3df41338f908baf092c2eb81bd05ee1b2c00f801300320a4404f8bb904b601cc61286312339175e17b824b0d96175c20b85af003e004c00c801d05222ee44309221081e1e445d7863590ca1d0476445d785ee092c36585d706fa0f8c76c86b1184a1254213801f00261094148919d04e617c475645d7884247ac00980190846070c0ec921710c61d8c70c8061135e45b22e3c2f7092a007c22ec2eb04d90e5e6fb826c86fb0df41cb89750f1625ca1cbc7910f2e264a1bec98f13221e344b84339803212340e185c6849718d461e8495003e092c1bb8f5a849730f431a8e9910520e5c36181c5092a007c1be868304960ce424a8493084a0d5c1f183dd0ea63baa19cc2c904d9092e1be85e9072e18c43418339045e1f4461e86351d32104c41488e1038a092c24a84270842007c2128f7d07be43b41a4834b04e2312475688691e76117413b88e511c61e2c473445d8842108c6ee8ddf08ba33da1bec397187a18d474c88e1067208bc24a8413038a19b400f801300320df47be827307ba103c1a59089013e21844268859176e07bc419880f0bad0df64148495090e1a4c13a824b06fa3e12624c01300320254714482991c20e5c36181c50c6a0ce41178c3d0926121c2138421091a108c3428681105248c45e48c491bbe378c7ff8e991bc2186c3238457189523861cb81c5092a007c470868520b209c2470c3970e52071447087351ec1238631a8c3d18b10e5e21089e5092a121c1cb868b0bd2238431a8729187a3d8462cc383092a124c7818c59081d3346426883d017a2102470c495090e0e5c34585e90c6a30f42128cd11a7223847758d6d86ae103a69cc42113c9337e485887b017a2262668c635187a0d2c1a18f6111c339bc249801d08263be40d7811f1ada1ee444c4397867208bc61e8421072e20a469c88e0872f18d461e8495003e0e5c1c18f5a872f30f431a8e99067208bc34483970cda12542438427091a108c3218cd10c3638b41ef90ed184a0d0c1b083811f92242c4bc8421084a07bc38485d7101a20b466f89571a031c5427b4cdf81821ccc43e4cd1867208bc34483970c6a30f424a8487084e12341f18741184a103c1a183811f92420c564c90b10f603044ab4a21914e3b3449646358c6a108461e837d11ae0ce41178d391053007c009908e8c6b18d4414828d241a28841be8ac918cf3b9c632c3ed0d621e22510c37d105218d4146920d15923b9c24a801f04e6426472a48e9884e108c3568e5290530df4510463586fa28841be8901067208bc3e8837d12720ce41b2824b0cda12542438421084618d4498868b03de37746e985d70d860e944088de31bbe244c41487bf04ce090414b88ea8c6b0df43418934871f04246c0424b86fa0ce41178c3d092a121c210863504961a2c3618dff071e078c4748939126207bc480920d126e40c43cb8421084637f42138019091a47d46a080931ca6191c22b916c91d3108461e8dff067208bc20988e90842108c8b68dfc871f108461e863504960e3c1468dc88497)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109431d87a71c560bcc59387111f890bce31d82e30f4e18dc16681e3075215540ad8c4b0f36242c4b789790e121bcc2b585130f9e255c4b187fb0996139a166c2cd241a0b3417183a902b600f41258495003e0bcc3cc879306563b9c6848d9913250bce16682e30752056c12582f3065715c438b8ed10f750bce1258421007a3b9c171891f02b6125400f8861037234e480c82ed04d90b3617183a902b600f412584270842109416685c506560f5c773891f23d615ac38f8399131e243485a86710ec63ab44718d391a9a374c0f78f2f092a007c179439986560b342e283d702b60ea4171891f0ad61c7c01e8ee70496109c21287990f26243c4c98ead124a0e643f942f385e60fb413947f38842374c0f781f1119a1fcc47243d786560b8c1d4815b0ae20f5c3f5c96f0f9b1e744c443d785c60cac0ad83a90ae215d4166824b0f9a1e7448687eb03de07c41eb88e30fe70bcc14847eb8f76121c2108dd307fe0e646cd892321ce39523e6c1c50f761cac3a08f610dee4504483897111e61f3446281ef05a2368a3e6d14111e6071439587411ec21bdc125862712da0874313896d06c61ccc415882d10261f247788e4f0d2e1f3446e47bb8f7625d43c989708f771e743ca899087af23143ce88ca86570b8c1d4815b04960cac2b883d71a461e9c31d88c50f2a233a3d3c24b1a46056c1d4857105c617c64c6879512dd0f5e195870b02b60ea42b882cd05c6092c1eb86ed0ee10f5e385872908423d8469187471d2607bc6e9839912361e54493432b859a0b8c1eb890f06c61c2461e88cd03de262c3118985043216cc2ec88110f461efc19583fd047d0f5e16682e30752056c1eb85f1049610848f58763059a19c43d388d31a7221323d3c42103de374a2f8c7010f361554485896f0a2607bc2b589630de6255c265903b0f9d0f5e171879b0752056c1eb890b12de15ac4ab85c9818214b443d43d7859a1c04171879b075215540ad824b084247ac3ab863b11762314188856b0a26230446187270996139c3fb87fd0f4e1e8c2e486f2859b0b8c1d4815b007a092c1eb82cd0be226bc4be89090f3625ac2b5852d0ebb35cc4a945f19dce3cbc319897d0f3225ea1ebc427084215c41eb92b508c325ac3ce897a87af26bc4b587951a4625fa166c2e3075215540ad824b059a25f448487990f361c144bc897b12d615ac289895312c2132c42c84e71a721ff45e487a30de50b36171836b007a092c210902f135e3b9c8f583d7131e42d448687631e6623ec16688e31a7221821ebc24b05c626bc3cc890f1a7e3b5447242e3807a092c21384210be20b8c2fe89af0e261c6c47b893712723b9c480878b0f2e18cc30e8bb7127622f4499882b1066086462788130fe618248df846085c717c41d4855502b600f412589310f760f5c49c85710aea24bc495870705c622f4313863b126624dc3c8893b228223ac3ae821d12022edc41586d1102607c477888d70d2e1f3617986ca85c700f4498803d02b60ea41eb89390aea24ac3838571125e17c42aa875d120207bc17187eb126d0b8e21085f1007a0f5c49c815b075215c4497875d120207bc6e987bb0496125400f870b0ee21d1c4898d7704e60b8c148475d807a092c38b920d0ee224dc3a0879112750f5e12584210f7647ac2f883a902b600f421187010ec61d5c33888d70eba24dc390878b0f2e24ec497856b12561f3445e8d8106e623ac10b8dd318ee17240f7890123f621c4399882b105a0f5c39e8a2087db0fb4358903e8f9b17c401e824b1ca221423aec03d049610843dd91eb0ec617c43ae863b11791d762108dd3241a07bc48045f1807a17c449881e3075215540ad824b08421d7449c87010f7647ac3b1867111ae220c49b8797125e15ac49587cd03fe22f43688dc68f9b24c40f1801f002624041068bc30c4e1f34499880f11c1220e3ae87bb0be20ea42498487003e004c44185770e1e433c31d820c91071084211803d0eba24e412587bb23d61d8c70c86230c7224cc63e89288ebb17c41d4855502b600f42b88575125e24ac3ae89348fd71b445db475d807a24c438381e304961d7449b879112761b443a08bb70ee21c5c480475d803e004c31d8d708be30ea40ad803d049617c42b887130ee224bc3a0893b0f2224d431789368be300f449a803d1272092c2138421084a108c8f587630eba386463d85f111ee18cc317861d117a24dc499878b0f2e0dcc10c8441127624bc4968ead1d9a14543f5891287530ea401e88830b2e24e2627c457007a092c2108425084617fc2208647125a40bc3c347eb914e36fc43847bb807a24d21d4c42104962a742cb8c4f02b600f4773820718f233dc2109018840f263c3c98993007a3b9c24a801f1b31056647281e3131e1e4c4c9872b06de1c8401e8ee7038a109c00f8013084a2334105820705a61c6c7b08ead0c3a1ce44928f2d06260f2c1d48219047e1edc3dd87df1d821fac77f838d080e3cc40ac86b1087a22d26cccd9904d907ae213842103d607b4487897d0e3617f26ccc495003e3ccc3a682709b030b8c9014d4d80321234046808f0d6210f269fc03d1dce092c4318d3985f20a4263ccc791d79342663c89731dce34e468481b910c534e61ff90909a1310846d48da519ef0be44314c4f8b2e312c9068c4b187a243c12589af12fa108446681ef1bc2) (ReplayFast.packedGroup 6 0x63431d815900ba147c0c681850c5e14a401e86230546254c47a88af1286231c4bb8513059e0dac10b896101ae132c22084ff0a5a200c43c87bd246d0a8e3808671054610ac15342a3917e23b41518944854f23bc460895505470b3c1b5821703da16cc86f418d80ba109c2128e2b11f222c428f8513079a255c4b18727054625e431b870d119214b4756836b042e0b4443d8921031a0c4c1cf8a990fcd0a8e01e842b034714a44a3418582b2017401e801f0026006400e8529030a22343178aa70856147c447418582b201742948019091a024c0c281a30c760a8a0d1c8d90346214a151c51f007a0a8c42a842b0c5e2162151c529007a0a8c17c862f0a3e237c21588da8547004c00c85a30145084e457842b115106160dc884b0372210c0ac805d0a5206d40dc818710a620f4067863b108a014410b82d10f5d057e4a28627117d01763cc83f10032123444d8ee7123e08040c2805d12461d34799809302be238c7d6886103470be4050415f892a007c920405d830a0fc43cc8495003e0e2c39f839f03463e8402e836b06c63cbc48690cb04e1017626183f104020a9c91684c3123e06d418988b3079e0fc47738427091a108c798886100ba238c167838d0fc61f943f087c70fd2101c0af8213043a186c796415f8f6a057c15144c3923e06d445983cf04020fc4773848d0d2e1aac3588f2d1e620874430805d11c60b3c1c682a589860a9202ec2f900b9068e18983f10f320804153818511660f3c773836d019e068c3da86d10d561ac4796821d1e611b4610984270846186c796821d19290a9e773842708461c9479686ab0c360d4c3c441a38f320614459839f079e1f8c75441858402247c1f88ee70f32108c1f781a320723b0c766913f0d2e1ac449189651e5a2e2c7988b1506261cfc1cf821d0da20fc4773891f04020fbc89f8f2d043a06a406d8107030a3bfc03c8d4d0fca46b43e38f2f05a20a9a368c87d06da034c3da87e31d5506a61f781a9205917661f78e588b4714b40394597807a0ea44a8862f076f10ac4b54399807a18dc31d832b92f210ac4ab415982b24974093832a8497108421281ff8e3a13da0acc1270f3607fc0ac815b0a5a241c061895083ff1e641f8891f121a02f40618fa10a4225620adcc4d120a02f443a41598a3e239a01ec03d02b2056c1db839904960fb42cb851f03fd165e125859702b20e643c7890f0b4602f443f45a382b60edc125803d0a5a0fb22cbc15902b60e6401e8901017a030c438852712550fb6436893b12721e3449742e38be224d2125c15b0e160564093824b092600743b8874705c50ede01e8597076e24e40ad8159024e092c21083ed1539165e0ad870b09cf3d041ebc34d1cbd0ede0ad8159024e092c249848708420f5c293857f076e05641cc815b07ae149c48784618186256a1ebc3d702b2049c0ad83ed049610841dbc3b723d50fb624984870afa147c2bf43b782b20edc2108fc287af05641cc887f017a243a1d4c98b0f3625ba1ccd25d02b50e3e38b8f4085e71eec7de415b82b2049c01e838f02b624e449b878b05e624ea1c7c159024e056c195c20105e704bc102c493003a0812100d0b50f321e4c4c9415b82b6080400e8159024e124c125926d05c7048c09742cd837e2142103c72b0e8207147b0420182b200f421084250402240410380c31a0224aa103c03d02b20b34103893b0f2224bc2b48d8a859b071449a42078e821cac7b087151b1508062138421084a1e743c982010e2a13dc2b487bb12de1cac3a081c50b1908167618122840305640938493084200740ff8e61023e3954100820511fe030c48b4205873a0e3a100c8a5018622a20ffc95d018624420adc159007a24dc0ff85970ad225640ad8159007a24dc0ff856912b2168c05f887c83ff1eec4b8872b0e821f340e28f610e2a1c5c4ac815b818624320acc03d049612542438421003e056c1d482e3059a0bcc0ac82010ae215d43dd872b0e8208144b887cd038a45047b0886904aa07fa102c24b007a056c1d482e3059a0bcc0ac82010ae21eec3a0857503c615541b7879d12de254437e8ec908c21b44399420183c6108400f80131dce247c8f5856b04023cbc1068bbf06d6202c30e8f2d043208143cc895b121e1bf46f483fd03050816773890d12b2263c38187631b7601340288fa110c206d417c80a484033b9c31986271e5a0804408880d0f4620b4102890d0de6263a102c799176e243a100c2010f32256c4be85b30dfa1762100c97b131e1c0447041ffa032439c7df415983fe0b8c179824b02b60ea4195891f007a3b9c1668421003e004c0ac871b04160f5c431842102b60b8c179803d04960ea41958ee7123e0b340ff81590026007c38d820b07ae3f720ffc24b08420bcc0ad83a905c60cac8f582cd040207fc103879912f619c4471415984961084179803d02b60ea4171832b1dce47ac16681e3084e1094797836b0732081430e81591e5a1e643ab8219216a238c75682d3124608fc3db87df1cb50e66773801f00260e6410543d783720be480c4399923e10842d7901905f23fb2179c2cd003e004c17983990c5e35c21ccc2e30752056c12583990ae2348c2f8439985e60b340f182e3075200f400f801324ba0834625861f1df62604485887b119223c410c836307621c140288dba85e70b8c24a8427003e)) (q (ReplayFast.packedGroup 6 0x174097888a861f068c3cb80e90926007c0098019003a090c093806906fa39bc91083e30d0e06ac35788dd115a047c43b83bf1caa246c18983d3061e1f8c1dc91e9227e1ac44b6821d11e501a63cb8243024e124c00e81af0386070408f884310ca20f40348e55109d01a61f1885f06261cfc1d583d300d21f8c1dc91e9227e1ac442d821d1095090e12181bb03862102121c01f0026006400e8893036e48820dac3dd1849068e074805d126e26441f181a306ee103c02e893704860dac73741a380ba24dc0d183650486226c486805d126e39bc0e083408347017449b890d036a068c43e4365836e21820dac05d126e03a44c883e31f2d068e43081b7188d03a602e877903460df407481b50f1624dc1b2836b838621821b2c78b0486104a1a0c0bd10f9090e1808860847f0ddc1ee8410836b068c3bc837d00ba24e411f895b036a14ac43f824303760a9e05f889c8487068c3bc80e906fa017449c8243054e3be2121c1a30ef20df411f8493090e15fc2d841b5847e256c02e8939036a0ddc0d1877901d207141be803d1e7610ac4be871b04861e9418881c108210c4644e895b017e21fa11fc1a300ba24e43bc80e9047e0a9e1808862847f1de40d180e9038a017449c81b50e3a090c1be8377047e1052121c49509260d5c1ee8e02847f070c43141b58346263c02e89390ef203a41be890f06d206d41bf82fd0c4e2614319897d182620ac409885d11fa0f7c172837b037621fc05e889c836b23340da895b0346243c02e89390ef203a41be823f0a3a23344be898f06d20df43238c1311d220cc47e87bd064a239464e8862847f06d44ad81a3131e243c37f836906221de4074837d0c3a18c44c28f3b04321c8c29085090e6621fc4b3882b01a611044098ec10efa18220dac1a3131e243c37f836900ba24e43bc80e906fa00f411f89850e6620ac4098243119a086415386311e7606d422d85d310c618241c081c11bee1a7447e42a78c8e14ac624424383461de4074803d0c6618f44be842b1e7508fe0d1877901d200f430e897d085618944a541b58346263c37f82190ef20df476782cb00ba24e406180c1113a21fc0da8412834749740d1823f0a3e255c2e4890a847f262c3c6896e834718e431781a312fa00f44a5842b12b608fc28689730b0e259a0d1c62f0f1a068c4b5925d0a5a18bc484851f0eb9068e31c878d0e46004c00c84230346080411f89510a4e143443b863b12be188c462807301a625b40288371088208648e18bcd10321dfc3ee423fa4ba14b428f8905047e07bc121423f8a3e144c4a7862f047e090e31d88c0847f21d400f80130032108c1178051041a01cc67c84410c462552100c9410a3e24f20d1c1a3070600f421586230c76251445f925d120607bc1b282190f1a00f4215894104021efc060823f10e60b2c0ec4201903221745d688ec83471de402e803d07da147c49a892b0c5e14a44988185885624a202ec03d07e201743bc878f07da080471585290a3e18bc0acc94b12b610ac4be405d80ba264c0ac83f1131e0dbc0c2897d0df6068c884818c834701744c98159123e0fc44c7836f030a25f40d18f170a22259c37d8721087a42c445a8925079e0c4c06b87d31dce064c31e8f2e8347263c01e842b12b6304c41588351026063421e88b5216224940d1850912cd068e39080d70da247120c6cee70d2e1ac43558f311e5a08747784185830a0fc40ac805d18ce264a0c2c3f102b201744c98ee70c3a3cb44c7836f030a063479781931e2e00f479882d1054e23941a0824306d61a5c0d1436b8f7e20d43db88130c0a1b3c39943418846117c22d886305f2381a153c2d106de108c15382431062117c22d81e303d61b2470342a786de1edc3df87df106a1ccc21384250d9a1bdc72d8ead1249068e3418cf70d95064e7738219042e3cb44748f30831b18cc773418582b20fc43188ee682b301745d7805d007a25f40ac81850751056602e897d007a05644b981858a52252c215851f12b5056602e89930c4626144be803d084e109431d8639119a252c215895b0a4e1c3c43f8ead0326249410c872507960c4c293887f06da0144286896701a63afc37340cf8e1e433a02ec42708461e6c0ac805d019e061443683a90d6a3ccc317896d0db21d344b5863b123623141cf836b043218e44a085970a4e21dc0288c43219e241a0c2c0cf02b2017401e851f030a06342948c65054506360c2803d0656068a0c2c3f1084e109431b870d0c3e14b43178e2b12ae232443d89810a263ab41b587250432258c49084cb01a60c4c1e58341100a13fc22088f0819f056402e803d019e061428f82a7031a38ac294862f0545063601e8495091a144c761843d0bb21ce42968529031a187c31786ba831b1a5c0c68947117e24f44a1893f122a1aac38184cb06260d8e6db8944831b0cac3558363085623d4463897710f225840c6891c86c723bc460895510ea253c48b818d85a21c9402880d303190a9e294863b0732251a151c94d12fe10ac4ae41858f36108c43683a911e63b344af863b075223141b5821705a2188c317863912da25ac4a085970882149c8e0887710321efc91b40cf82b201743cd8185075223cc456863b118a0b441d4886d084e1094311863912da250439285970a4e1c3c43b8ead019e014448d818d862630420c2c15900ba) (ReplayFast.packedGroup 6 0x20ac41988130f7a090422d80510c1220f434e8381038237cc42541d989b60edc42b803d10b205fc1a0884b03b22174312885a83b30d0442584db077221841da88591032204c3df882b064a0b34424883d05ee07621a0c2eb07be30a41a0884d018220f21dcc03d0c5e14a40bf43b7807a1e44430885f0c5e18e40bf43b589b6211442f8633007a18f40bf43a98752162c45143a98b0e0dd4461439988b61164682437b810e38e2111c4270846088a1bac42508460394283436b87ca27721b4cab51bfd017602e8069127103a603480e9132507ae0f181ea86cf0a1c80b43398e1a0ce21b2c73113750d061c0837a85cb0ed458242cd86ea2b0a0fbc1a103ed0b161c1881e84931bf46e3423f893a3dfa102c2c5049107c6024921483db07546404151897205420d4c3e31d4501fe03f8bc480d31d54034419385062a220c4c25b2575042624588d081c31b042de40cf8966195a066c86300d3033406780691cde06a4180801f0026006400e88610f2e4882034c0e1019a01a407481090326038406780cd00d2104c65782cb05ee0c041758861108a212c42486310df2368c0f688588213104c180886481c3064c066806901d200644c683e30a2207c4390896303520b2c166890b047e1e944908899040a0c4c295887b06ea034c08488b1087a1a5c07080791e520ae417d88f91192085c71141098312042402b42cd83260b34295887a859b064c060898283ff125400f830e83e3033c4c441938352033c0c981f1019a01a400c848d03fe232c1bf82fb05ca023c1308eb283ff033c0c981f101d226340668495003e08bc0ff82cd061f0bd413642cd819e21820ffc427084636720f8c0cd01d2064c4c683e300d2017437c894703520b2c208842708460e047d7887b0e8a085c10c88f90d6a26020c9c1930353033403484128327171c066418d9792231c45d81f1117105fe42c88530856215208fc3b712a1033e066838300d203a4067811f1319033e066806901d2033c0bf818d13f214bc2918881018225720c6c383103e0c0431c885282ff03341c1817f0c7218bc0e28729019a01a4074803d092a124c15189110e1e08fc701417f819a01a408fc3e30821033e0668069038a1ca407480cf08ae18bc01e86d90e1e3a6c15140cf98ba3d82066c0e900ba00f421384251276033448080cf126a18bc31183a9126224cc4388367023e10ac495870f1d5a18ec48988bd074a0864636411f80ba033c08f8493090e24a4291857706d5047e067805d019a240402e851f125614b40608870819f01740668901126e1e5c497811f125a145428480ce823f0174074893b019a24043828ee7126e0da43cb892f1d86244c1d2873f02fe047c81881a90d62041c79883d1105e3bfa08fc17f00ba24dc06689010e0a3b9c1b48797125e047c78b803d114e1484495842b126218747968441104a1ffc399417f80ba01a40668901126e1e5c497811f10e243f4495817f0b6106160b4805682ff24042b580bd1115047e295851d019f21c4060892a819b0174212842701d224ec0c28ead12260c4c03480cf126e1be43cb892f023e35bc39583191ec21ce410287211dce00f40c688a720620fbc0d4817f0d2e1ac4355818110e201e47988f2d019a0dd41e8821d0fba16c474b88390aaa0b2c3b4866d010d0636212842701d2017449d81851d5a033c49b86f90f2e24bc08f81570681061602e80cf126e1be43cb892f023e222c01e871d0e3624ac498842b1e2e14ac187411f80ba03a449d81851256047c78b81930db21c6c498805d126e3b9c074893b0c7a3cbc1b987331056204c0c68f0a832724dc78b8511125a1c8477383190e56109c2128f611d5a1ce4489831311ee18f431289311e5e3cb42d983730e7a482a08fc05d030a047c4954185884210942b581fe823f017449b8ee7063203a449d872b007a109c212842b12621c6c3198f611d5a3cbc4898dc710661ef408f8f0510e1047e77386331e5e064c02e893706e61c8421080511b7e090445381e320621b0c81740cf80ba24d401e862f0c72033c0c2893080d303a402e8493090e108c034811f12760b3449789350c4624cc1d4887106ca222c0e4857d0ab23b34496863b0c722f4445e892900a232421b2c05d023e01a449a862f126200f41b280cf073106160c2892a86cb0174034811f12020d941b543a98c5e24c401e8527125610ac297892886d724d43178931007a0dac1ccc92b085618e4494436580ba047c03482cd126a18bc498870101d224ec31189330926121c2bb814d0a4e148c72a88710c7624a44898367117a0e944f442cd80ba047c1b2811f00ba01a428f82cd111624ac187c0bf10e1047e0348493090e0c3c28f81bb0afe047a0d7c1af10de221c05f8904835f056c44780c110cd047e0dd801d092606bc08f85990f72090a187c0e9084a108c187835507c60f844ba88b70a0e0e362c48968861f0c3c0348383081d0dae210842518b10c3e07485c7131a10243c4849508ba0b7c51e80e90b8e3b0c4c641a388be345a034c30f06d60e340d1879701d201a46d7438d8602070c737436b861e0174773836b0d8e40c21b5c05d03461e5c497836b01d20174761893a861f03a402e830f12763b0c0d1879700ba0c3c497838d035a21421c6c05d061e068c3cb892f06d70d041b2c1b910a10d0600e8493024a))) (q (q (ReplayFast.packedGroup 6 0x8061a1834d040106a6066806701d21a0420b81a90b5e033403380e90d02081c5f480be840f019c07481a90ae2007406686810e26081c3198ec90e8e42740af80bf08460c0417c86c70bae0874111838f0b5e33fc22c845f1a36107c6754223802600647828072843b228444d8793111506a603380bf05e60c0403382f3017e088c20981bd0a71033603381a9019a0bca0d4c067017e1254246839b038606a4325821d1b661af21cdc067017e0e6c0de83ad817e2bcc1a0439b8a72019c111c22306830ef44c64223817e109421183010a0e0d241aa840e819b03341a08222871b0e6c4ba838d116d0e6e1cd88ad0b0e22aa1cdc58b0b1e257a1bfc97f12c2163c45743638856253a111c06701d103360af837300ce0a8c06680bf0f2635e4180879102fe047a10ec64b04461902033c39b043a019c1b1864b017e01741bf83e305f62c0a1d4cd3319c10e6e03383631cdd0dfe02e837f0c950e3e1c7845b08b2347a1c7cd1908be39021bccfd90c950dce195815e86df109c21283be86c70874033815f07ae0764195421d843a0f5c1d142ff8d6a09b2167c2e704d9087603480671315062e05f868700d2239446a8ed91d8e2332033c06700d202fc18083e30d5e062c43f821d121e02f477b889c843b02fc3438301092a007c0da8270831702fc03386870307125400f914104d9019e0e2815f017e0d8c02e91411e8207641d18e610dee1c5c10980cd1af20dbc1e7839b00ce24144a988ef0306223c0c582cf11b60be434286cb0d2e1aac4aa821d22123bc2167c2cf180e393a0c1ccd91052236a033c15f07361c5c05f842b06f2060c06081e3071e06fc061837319b2063417f806687371c5c1d4842b120a0eb41d7839b11b50ea61bc83ad075e237c1cdccd906e7223c215889686c707141b183a300b90d8e1b1815f038a24c4215837312550d8e0e2815f06c60e6c48f83a38e263d021cdc1c512d610ac4a8837383b201721b1c1c5123e1e747a087150e260332169c1c50735057e4a381c505a6057c1b1837307370edc02e437382be0b4c49489410f3a25221b1c92912821e544a642d382be02fc16981ff06c60f8c3578947038a3d0438a870b0a750d8e0ff82d302be25042138425129a251c0e2879112921ca431d83830c5e1c2c31186f50e8e3b6c48a8943117e007c0098903041a07bc4a2894d017e007c0098019003a3bdc8768aa511da29041d1869d1bb507fe0ff80be861f0ba418741ff85d207fc05f415f82be251a192c73f07963bfa169c069129508060ea82cb0829057e0af88bf040225241b980bf00d2252c1d489430df61ccc41987bd05a60c9434286cb0c8e1aac4a68793193a24a2192c949117e250c46c832511da23a432342d3817e0bb417c88ed1bb22362100c8bf017e07142cc8427084a1ca4296862f0a2608040348873128624fc383894b06e2034c39384cb0e163d0437a894d0e721d1c48a831307aa06a449482d305da0be447688d9042e308c72d42d380d2252c39481c5084e109438586f50e8e24541b1868511b20b4c1cd841c86c701a44a58729038a109c212870b0dea1d1c48a83130e7218bc4a186cb0d2e188c1b141a9835202fa0afc15f0c7625220afc0bf05fe01a44a583a91286057c0bf892882bf1bec034894b045e057c05f82ff038a0dbc3c98733129a20ac41691411e82204c3e488ed0e2e08744818ef11c9e1a5c46c86850d950ea605f81c50e263d044a68793125206a6180817f8386104a066c17f12b102fe42f81a9077202fc42a885f038a033438a8f4117ba0ea21dcc51f077105fe4a4842b12f502fe26d803d017e06a41ef852d07c205fa1efc0bf03520f7c28983ed07c2136c1d4803d10b20a8c215879312910fb6066842508461d043c343e187522ed442f863501990f7e05f84db10be06a41dc8536871f21cc2158878817f0ea40d485290a5602fc1b6836f10f902fe06680bf071e1c4c42c438f8752217c1c787930c6225ea1c7c85f038a03347a0863112fd0de63898717121102fe38383a910be06a406680bf01860304433887d19b21ccc435882d0f92393a05fc5c510be06a4066801f00260e3c486887d0e2e02fc44d8cd908a20cd41bc820a871f0ea43c9838f07521e4c1ef438f90be0714066886f071e22021efc1a9019a02fc4328841109a1d042b88ec487a7110468a43bf86321c5c37a42fd8e821dca103c42708421a042fe41a98352081c42882fd10ad0ed63f58934840f0334385820710ad0ea60d48850840f06a442880cd0f2a217c103886485fb1e744304249925a161c49d42418752233a0d4c0cd0352215438a82410026007c00c801d049215a491082fd068a3e4a17ec0cd0352215438a8241081e0d0c1c18f4110c21e4443242498842109427b42418596033401e81d504921c547a08865076a217c17e82f7019a09240098241003e1e4443085270d2a48c466843b5876a215a1dec3bd12dd0ede3858f40876b06a442a80cd0683108421285691a0109260d48854848306a4066885503831c540e041d98e2a3d020e0c421084a15d427b41a9876a03340e081a910be1a5c06687410e56109c21281c50d561bd442d87130e161c5c42c8861109a208c40b8bb68383219442f84db076e215c01e83b5019a109c21083b910c20dcc0ec87130d0217f4318861d03c6214c42d82490432) (ReplayFast.packedGroup 6 0x19c22b801f0026243c10681ef20f213146f540b1803a13c4398801901624894487809b084e10941be8ead0315026e398809b0163007428f851d00cd007605f81ff02fe007204dc0191cdd007600e8019013639ba00ec01d003202fc24a801f061e01a44ad83e3017e0b1435781b7054e21fa04dc01d003202fc343830100d2026c317863902b1026e0348019092a121c033898f0c7a18c434986cb0d6223344ad88fd11ca07ac37e8226803b03a400cc01d00320384073809b017e06dc0ff84128137034c04d80e10032007424984870682148c2bc80b11131034e00e863901a6026c0708019017e0bcc1808be881a7034c04d80e100320eb417940d3803a18e404d80e10032034c07b820705c5034e07080190681026e04d80e101a60c1a091c34b1ad9034e0708019003a02fc291850b01a606ac1c640d381c20064179409b81c2006400e80bf013606f429782f28137038400c801d0246026c1a085170719026e00e809b01c2006409181c908ae02fc00f80130c7a18c41808e57013e1a147be820b185206340698bee824702fc0d580e785c618e417940e181c21144070801d0a52039c00c80bf06ee328c17c86850245039e070801d00263b6c00c801f0a52328c21786310c7a082a070c0bf00d60074295851d035d01ae0dc812c8033006400e80e7017e01ac0708e57017e125400f82ce824711e472b40e780321cac3a0836f01c22efc09180e7092a109c00f84231a460bfc3214123884e108495a40e783060066070872b0e820dbc00e80bf003218f431882f90026467200cc0e11a46038400e80bf0032039c035872b0e820dbc00987710e264672073c0e10032021c04f80be8033038400e8479082e02fc17a83b5091a0b8400c8e610126354a070c48701c20b2c36481d50746277a070c01d01c218f431f8123025214ac07341298e561d041b78ac88247007422b908c81c30074070847903b20c5c2118ca70e561d041b787d100ee075408fce7b17a9038600e80e10a5e14ac48c80e7817e0ed41f186ae81c31254213801f084a03842f486891f89038618b872b0e820dbc070818d0d0a1254213848d01ce41241a1834d03aa0184207832907fa2402073c72b0e820dbc0c680e702b62212073c685017e039c0aa81b705fa0ed2070c72b0e820dbc3e8801d08ae02fc24a8487084e123403b8fc901a637ac6e6806109c205241fe888f1dee24aa069c42320f245b46f3409b88f2007203bc31718a100760918067003a057c05f80770a5a147c0d68513013618bc10982a306fe163c1b1409b81c2019c44c851f24ba056a03bc0670e161ca40948f610e8e01dc070801d017e026c17185f1037a06ac1c6850d1db6056c05f8f630486162c450409b82be038400e8067017e18ec3178623013606ac1c6850d04260a8c2c5811e8137026c0e4851b0719026e0c380bf034a0dd404d887712be246c4b688c512ea01441b8872701a61b9c18983d504323afa04dc4230b4209041248795110225a44c3805107a501de0338013003206a4039863b0c6e026c03b80668137019c0098019035201cc31d8495091a18ac35b80bf003a026c04a870b0e5204a47b08747003e109412782e3253211f20d4c0ff003904a600e806702be02fc21181d50752025407f82cb038a0d3c1a684950026006424680730c561adc2d4412381c2019c066870b003a1ca40af84230e823d041b783a901fe071466f40e180ce0334385801d02be02fc0098019084606dc0d881b901c218dc317807305c60ea47a040e1803a02fc0dc819f036206dc03380cd0e16057c00980190846048c03983a91e820e34286811f01c235e2091c0670e1618ec27382e2819b0174249801d017e06dc24381c30afa06f40338421084a01a4066871109ee01a418840cd913a019c48788e708c1007603380bf00d20074074805d058a0c044c5401d803a019c05f8495003e04a40668383072d033600e812900ce1c2c24a8487035203343a082d30d1e048c2ba876e819b06a400e81c1025a03320e0c1c1003906a600e812900ce18bc0d4870b1e82357c69141a985c604b62b885b08253019c05f9189025a04a4344862f082e348c2b882e2825b147c67385750e823b5c1714129817e4624033870b02be35e40948f41019a33641b9412997d60752091c0670e52057c02e82d306de0ce419540cd82be02fc151811f0f2a0cac5798d78803b00740e281d5040230c4202893480ef147c1b9401d80ce06a43858f41025a033405f8495084e1234211801d0706104c6fb830105f6462420886bd06720d4c93b401d8352019c3858f41019a08740d4812d003a124c03387290e16109c21286f50e8e048c066815f017e125400f8013003218ec317812915fa0be403b86cb00e631fc13982c10a0504a600f8013041a108c03084591baa36ac6c18129110904b603381a90e160334394815f084e007c0098425084603dc37a820704461d1c31d86810d0a08341d3818d00c211646ea40f7892607541008317186203dc60c8405111604b4030422380ce06a438580cd1e82081c10ec2e30a5a147c0ad8898840f1ca43858427084a1bd43a38e77082506a603380e9100e0172070c7950545033692e806780ce02fc0d48ca30682070c06682fb0825033603381a9019a0d0405f8ca303861254246842308260ba477e8c4101c1)) (q (ReplayFast.packedGroup 6 0x14e4299862b0da6163206ac41b09f202d4224802103a2002c06a83088647406c6bd43098e4a07cc0fa83230bea3bc2111c49f0d1630042bb41fd8d86127c32d81fd0d760c243ba41898d8616bc24f865b17f234ec13c806107fa051419483c90eaa1a2c2e283091e0210c2090c11f21d201de090811f040a3d4c361847900ee062411185ed219a008c12d80a100e22a84119d25d231d088e03b8d9f01c2441c69d412180fe09e41028f530d8604841198d2f006a406c02b854f00c234dc1f18223054d08ce0508f5300c20fec1e54121893e03841038c310a9e447c60c407f9ea6047c102804d00fe04846d3849f087e03846a284b1006a16bc07f8061028a01ec0ab90131afe153c0a68ff302e2439c35281c70392134c2838ec3193d048607091071a89047e7a9811f1a0a00bc20d81211bfe116c10282331ea6047c682845b18e22b2c6e690cd1a8a12c41cd4121a496081208fcf53040a0cb40908357085239ec08f8ced01c2441c66b4121865a08147a98357085239ec08f80e1013e335c01a8dad02ae406c67185af0a9e053409083931f310d5e1028f5306ae492c6894357865a08147a9823904f2127c32d86c300c20ff4194814503f60f242e2869a865b3d4c102832d19f6127c1e1432d865a116c017866d0d2e39e440e8821046a1c1c8539110865b08147a9849f249610841df8dde823f047c64b41898e5a0d741ab872918aa06244ff4077865a01da11fc14b23b90816361865b1ea6109c70782051c6e08fc6868d8f1a3a1d541c88d61076a0a346f543b584ea3d4c11c8061028a0ca40f983c71ede39921c8c6c30cb63d4c21382051c6e363c3aa8d0d1a3a08fc13a8e0f179e37ac11c82c300c2051419481f31eae0f1a102cf53084e383c361865b040a35841c88d1d08b639ec5f785ed051a422c26a43919ea601840a284271ea6383c1028d61217237ac32d82791cca0a4c1da80610652041c6d68295053232d465c816d072207cc0e883fd1ee10e4611b82d10f6a0f041e487e30e7e0e421dac0351ea6406c6c942059ea6109c70782051a3a116c73d90bd17dd08167a98427197632dc1028d9306de447c6e0437989be139440d42059ea6109c65d8cb70d86196c1da8dc1027211e41028deb05860de403081550bd20ca419a8a74858f3f6484442058d86196c2f6825b0046081416344279ea610960a38bb300c1108e6c785bf0eaa14f4696855e884317b42f58dde882314fc82b42c7876a00e423c8379058e42221bcc4bd22d6368435d817b02fa184c94e8378880f1bac36c84f687db3b0c4ee43e380c20b8c1fe8da687c30a1c140841c87bf17b493243d78ec63e7a1eac4bf03810f4e35486b303510f3e0a2860e8797104c4f843c38bda0efe14690a2877b03fc2f6825b0d8611e4550925d19650ee63b2860e876f12747b643b582e6455a1d7c2af20d641a21d6c3ef1bf10ea6055813101910e9e0a6908713bd0e8e36481cb8516072a119ce79046620821cdc035083649fc8da872519190e6626d8c1483d343cc0f4426184c21b2414582af218241a4182801700220f742ed41cb813205bc53182ad002e023c04581cb02e643c2179c2f324c90e5e075838d8652051406541018d8e0b2c10d8261004a1b0434c40f9820203e47ea437f84c6093c78780cd039a3bbc2074179857e05e4066437d8a8e31a481b8ef486eb47446a343738cd23a0a1b7c09521d6098c631434380ea3cac08180fb088e0d0a1b1c017002201ca1a1d1851fee414a189c55306250d060e880d2867b3a0c6954339865229d2195c41713650c4e1ca82a686232acc6a4412d83b604b20f7c1ef07850c3e15790691caa1ae2185c41305c627aa183c5f308ee472c12d802300723c7491d8f8085ff12f40fe40df8dba13c406f40e1897a196c361916b01c10bce18481c085df153c0e042e3880a0ffc20e42d38ff20bba167c3fb13d50b162e2833c854f36b47328157052609ce61c812484e33e6c13882c1057a09ca0c6c03903190a8e1bb832e84e7140c78a424b882e2c2a124c2b90251090e3928727088509060078e7c8457050c50e42278c1633ca112c27706521d941e44223871640aa10ec4770be6472c325870f0e6e149c1988cb280771cb439486468027004c01d421380261602105c013132d0156009805481b3004c06c420780263a12100c013191d07fe00987b083fb004c7a141eb80263c620ecc0130e8507060098e86835f004c0fe41a980261262010c01300410636117824f04c60b6475285fa8317476452240e180261b0c32d849f1d0a03845e586db0c1645ec2e14183806a406a0bfc335241a47ec278853a82bf3f642ed415b8ea209c20acc2b9097a0244794801722e2199c13980410d8e093402d830b0e9a3a6a096c661095504a63968b5281ef0f8c72f40e98a6618e429a40e782963f82070c0130cb612f424f8bf3209102fe29d80bf0a71034e3308272819b025451c40bf8e323e52058c5411e45026e1cc8e0708be340a034c54f24d1019e1c1870b07ba336a02ec013044a08ac010403d80263ee46418e58803f153c4d1401d807e12e44e240198e5e14c2009c03d00320174034801d0032004c4c7852300320332009c019003a1cc4033809b0c7a1494466887f016218c44be8a2b1056204c31289850432470441184af04960064466897d0e62) (q (ReplayFast.packedGroup 6 0x13c2cb8d29213e3b742c5459780be359420c854718d24a9c055838b0c9a002c145908482ff085414785970ef6115c0308283093e017c194817f05161b7a0bfc5af051605fc577458b829a153c2c5459780c2127c02f8d210b5e0ca40a290131926365c0ab90e71ee63fca1d3cc551a76127c165821b0b5e404c1d38d7a8b2305342a78329028a162e06a8a788b030a2c17945698596086c0d1849f062e017c64d828b0cc2499417986910bba17a425f876b0dea0cdc23044d586522cf20d1d00303450f7e3b284d4843f42c491689a683470a3c18b81a300c212ac030805f23d2156403082830ef60a2c58641a387be0c5c03081a317ca34720d1c05f0ab2085422d82cb043612cc5f281a31ac232ec64987cb2046055c1498d93051619844d3826d060a0e4c00d8017043e093482e90968ab32f9472445439dd6436a1efc31707be018226bc76509ad12ae5f28dea87bf38dc24687650a7e13520c4c18907be1e743ca8ba087bf06245b6879116d10a3e147805f095627741468ea107ca40fc164834707be27743a3828d1da61146228820888bb11b4172845c8a83026c6ff444d8a021132147c541051e0f7a2a0c25509560a3c2d6453795561e4455745338b3a3922298c661141908a61148aaa8763279c50483a513c10bf6750836b207d02de2428f8a80bf0ec402f80b705fa17b44ee828d1d4206d475782088a532f1c5d4423f84fa08fa1ebc27f07ad04b6146812c82b343cc0ac44d98dd61362257c00f095d040623b810082b7125c0ad4511893e3f22284c1c51ffd13de1688c1089cf09f48de44d98dc22aea1f6c1c3193d0bf602f90b900be02dc17e809f0d860fb217ec05f051a017c2f686c32366428c845849f05fa303c3158cf487db0fb422141a39c7e068c71a44d78a7e166c26ac14b0ab9132e76183e50d71132618b8db8898b168470344c396d62a2c1d58b40884f0ff421344af89ae036606c850689570a348d94499807e11bc75a44938b42124a24acae30f1a1e5c57244938b4a16746e0448d8b3a38da243c59d0b42383a230cd572026363222fcb9517261e3c5af445da22636141af444393e2281c3c98a0a884f2d0459883a516d5108e5488a8f0f162a32210ca8b14920b4453243eb96722b042c58b36879729fc5368a77073e29ba0e7c1c71e9a073a1e1cae3147e2b621dec3ef00790ec685e805e84d709ac4dc84d915610ebe5cc8d0f172e1e3c5b042e58e5e2672153c9d913c60e7c1d889d6841f076c146820e840b132403041bd87de0fac35e4189972a2e443c98b5e81c3038457682e516660e845a240e187e22ca457640b79f96017a03fc3bd1599017e03f8317054e33ec02f8de5016e34ec861904e816f0c5c03f805f230501fe18b82a700be02dc68a8ca7031203846ac8cab24be408c6dc807f1b21062618b82a700be02dc68a81891c0e08e471f81bd1ab245a422b86c30cb601840a582051c6617ac29f83ae840b017c05b8317054e345471f81891c0e08e4030814b04f208120dec4bd062e0a9c02f80b7031238fc361865b00c2052c0de84231c6506f60a58d151c0e09e411c820483130c5c05b82a70312017c68a8e3f0d860184141814b05160abc83f8e33042a081411780510a860c1404e81b7037a283a05bc31700c21b0c25c865b0c223b7c8b5904f05262ef41538ccf0d4e0f0c1e5822f04722f5468980b70b8a207422b89d30e9e19221e5c28321590f0e68290dd1a890efe526879b148d0ef656d878f15b90ed60229143217e02921d7c49d0d1630fc21a439b82c607f21c8c0290f050d7627c859086af004421b432d8f06011c889824d0e6e30b2153d14f062e0a9c02f8ca701c20c5c02f82a71a1a38cc02f8e3f21d220dc6dc42a7a29e0a9c18b805f1b7231cc6ac42a7a29e0a9a187cd45202635fa184cbe51c1d0a9e02f82a7062e356402f8cab194e01fc8098d90854f017c68682a71c7e417c71942a780be34341538c6123c2356a090c329028a0482153cd55242238d2130c28304f21072122c3fd0449089e1948cb10325081e16188091e2239547aa420589c20ca4090cd750191017e02f8fcb02410626362828b201e41a2090c1890242017c1459069072a1b1410284851d86016a102c28b0d8a277c8708b0e83fb04ec0f6c5a517fd062609081892496127c2a782071ea62ff402f82cb030a355c10a845b04c2335a0c4cf531a6e00d40c481210cb6127c2a781a909463d4c03081ed050643fc6cf41ed82423d4c030805f1cca0a4c2a7849f0d8a0a2c93282a7161e0e2c3aa83af078a188488b41898242017c16581850a9e05340b886c50cb60abc14592652182268c0ef8393075e1cb4310835f08160c12090c05f0d8a0abc145830f20d2395402d8a5302421d6a0c2c31b03d904861228cac823f1cd429b40d5893e0cd438e876d0afd01fe2a7849f0b5e053487390870afa13a427890a30ed61bd480f822680ef058c0c2405f823e017c1de807680bf047c03b82051fa2048403f8f530baa017c6ef8d5700c20ff40a2832920120f046c6838b0a9e0a9a02fcf530b5e03fc23c8c0d031200d425880370d86196c34b8e6505260a5414c85bb1b5a01840ab81fd091e088c3b580d50d723b0c74d8f9b039a1a2432282a700be0c8a06ac035096230342ff860b08921634859405f981a08bc031805f01aa) (ReplayFast.packedGroup 6 0x144c6a84161816e050c0968317015e017c6ff84051c761dec2c18d8d0a9e05840b2d0b120c248b421e8e3082c3104c5b640b78516050c0578317025a02dc10d818f00be01840e9849f00be1b7c016877b00c20ffc2d28037027e05840b281f702fa07fc57f8a5f0f4a15c40898aef16260e9457a41ff8a9e018414181c1212a12ec6f241f785e62afa0b2c6df03fe2d945548ac5022607dc5a483a116750586030813f093e017c36f802d0ef60ffc2d2816502c2094c1028aae85e70184141909513ee3792129c15700be1b7c04b807905962d947768a33140a0bec1748add1642185c10b837119523a520c7c28b031d08863d58ee8831f017c03081d3005a12cc3bd82cb030a16942ca8c1b1b2212ec022846d089e063c2808ce884370c5c0968143016e0a2c02f849f0dbe017c03081d30ef60ffc1cd821508ae01848688d3b05060ca457f82a315dd08162b8929483a70ffc2d2813f0736359404b8a231a41063e60d8d91040211b411040b7825a0c5c057814300c2074c64d805f1c760b2c0c2818f005a02dc71941d3862e04b405785a50286017c71d877b00c20ffc64d82cb030a127c0c7802d1c6612ec0da8b65140a0bd4179418f8736355a0a1c12d0b4a02bc2d880fd025a0c5c03083ff015e16c42d2805f03a61dec0a1813f040a025c0168d1d1c7e12ec0228c090336055c77486170bce11b491682e9031e2b72102c39b1ac1050e0a18bb283a7169402f8e490a7e050c3b2855c825b0c5c057805f1b8a1dec0e9849f025a369c030841307c62db43c490b120c23b741a2842713ba39b2096c0af062e017c6e2877b03a60a2c030849f186a30c402f82530506367c93285510a6217dc84a812d0bca12fc3b583370de902de02284bb08da113c28285130a02080467480b713fa0bc466641ff8dbe2c1a0e9c5b10926017c6e2877b074e2e548588edd168e2e4c1cf8060836b4184785874b0351068e3bd829d141648b44ea417f900213fa07ec41305c62d7a06ac81500361362066c241024902de322864b0c1a1cd40ff86f50ed602da057c0fd019a03540d182cb02fe1dec057805f029a1b948588aaf00c20ff45b681b507ba103c59e8381017a28d207ec0cd093e03540d1817f00be018409680fd0f1242c48f48f0b1dba0d1419940fd80c20ff43bd8b6d025e0ed455740cd81aa068c0bf877b015e017c0e9806107fa165c5f28205019a1e2485891e91e163b741a286d90662109a066c1731976018413e82cb16da2c3474c828d1bd6086c71f8e7b1a3a00e404a8fa5019a1fe41338eaf01fa1734007806c8437051410d420580c20ff43bd805f040a1e2485891e91e163b741a289dd06671b641998426840b08145578b6d076b06dc505421b955e2db40d081b71dd1074e06a81a302fe1dec71b848d243a01820d1c17f076a03543bd80af00be01840d1814d0dca42c40a28aae8347074c0bf80af076a31c410d837f01aa05fc0e98d7f0a8e12cc6ff80af076a068c24f805f0ef619847038d050a82454c40e85c50d163b7479385890dc5068e638849f04361dec02f84bb00c2154433081c11b9a15342a78f0b1afe04d455785650652068c34543b582fe074c19c437f812a16bc63180ff06fd094e36f8b0c82ff3b8c06ac0af00be035418b8e3b02fe37bc030827707fa017c6658cc70ab2127c1da8d21047239ec1298e430b32011425d82d5052611b466990af232e18348438501021241221dac061028a0ca41e0838b07921b943aa8d971dea02ac0ab80c91e72136c2478d6a84a709dc165804d047239ec721804509760b5414983b5215e474c7af91a11b2d05fe18b806100be38ec057855900be05fc83b8d2082ff16bc24f85ed02fe208426d90e7025905fe24f805f1996331c22b845b1c8612ec66991970c1a140482481ff19d2125c33f8fa281ab02bc02f80d50396384a06ac0af00be1684253817f04a603540e991911a0e0254212841d03c60ca42d78c6308f2476459b4425812a31d410d84591c1a0a6e5fa8ee884a702bc0bf805f03a6374402f849f043631d47a98e0d097615420e9c1cb015d05fe02f81cb1c2e135c20e40d583963812057c31703a61dec0bf858b04a612ac2c8806107fa1094149829b052e0184330827900be0b7411b80af1a5205342a780d5134642c450581ab16d902be20c80cf096604d484986550b46059c05791188b472fdc5fd87b30b370ca40558379019103562a7814d00c2078c02f80d48b230c5c0e9817f0b1608c425540d58d4a035485884d48957164414e806107eb0ff4147c27d05b5094e2c5817f03a60c5c147806104622f946b04231853a12cc3bd803704f249e4732823704620b6c12986a31e960fd439285b90c0e05b42fa428f862e018414784aa8b2f2f9465b4591851e34ea2c5c1d302fe0c5c6ab828f053a15a66ef84258faa01820bfc1d30ef60c5c0bf828f084a10746a2805f234635fc2b481750f1210742c88dcc8ad3153c0a6841d1b9a017c35280d5216205141948a78884b05fc18b8339884a383a0e9c31700be359414781d300c2468c6cb814d0a9e018402f8def01aa051419c41d380be156403040d18652051405580c50192034421581fb0326074c3d743a7972a47a45af41a3a0962cf20bfc1a3051e0c5c2b483a72006017c0308283093e0a3c0bf8cd71aca1dec2d78329028a))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc60681c502ea018413e8069025e0e841fe83f505ba0a4c14e822f1a5212642a3900500220e2c0694069893e16bc0a68069066e427c84384f1216d05d623c806302ee03fc030817504fa34ec0a2832907fa1f541e0829307160b74069822f06c505d6073806302ee01840a284bf0382153c1a84063862e018a06fc05f00c23c843b183fd071619ec0f782dc80c7453c07385af01fe018c02f8d571d1a38cc6d6815708f20904230406380c6017c073806701a30a442d780ff0cce0714631847904c618ec6068f1504e2073c29d844724fa431c2b983d280c7453c031805f00cb3d447f74063a29e017c148918100c60344032806081a31064333805f1ac6365472080ab1cca00d47f5800a80cb30dc068406380ce039c02f82910cce07142a7814d02e203fc2d78175001e004403280631fe6111c1368c0d03560af48c285af0e6e151406f833482eb039c03385af01fe05342a78171038a11e41998c0d02ea3f642ed9165002e1cdc06c40e7862e039a0bbc6cb00cd04b613e8d4e81cf04b4073817700ce326c0e2836f0d95039e0968d5701ce017c71d829d217215a2073c12d1c7238dc3b082810cee120471b848d01ce0182096c12d010e05de04a80ff08f2318c78a822f049e098c0bc809500c20ff413e82d7052628e4069817702e616da096c12d217204b402f81c91c9235841188dea8393075c69d81470391075e096805f00c2156414e83f483930914030412d80ce1b2c8a7812d0392391c6b08e3f1cca199c1498f1f071601840a283d6839304b403386cb229e03fc82380290392358c72084b10cce01f40308293251a08fa0e4c281043904b60e48e471bd6173c0eb812c83930f6c0e4821d8ec219dc240825283930a0413c8dec81ef019c0e2829a81a303dc69d40af81a235fa033c0671a1a02bc033c0671fa2072410e80670496384470a85a7094a47d46a4424b843a0d3c0e4c1c900ce092c10e84a50b42453c8fa84c70952359a125c0671fa2072410e806707b23d4c6ae92111c8907260338fd1043a391c0a3821d1c8e183c20b876507fa072210ec24b00ce096c10e424b80ce3f440338323094a0b8c125848723ea0dd2191c06707b20b8c12582fb9ea6350c9088e0885c7019c7e8824b1c1e1d84707848702c9092e18b828100ce3f440308763049509fe24083a51e79092e148824a844f03fc01181eb1ea61312033c31700cd060e0a38761207a12042af406780ce0ce47088dff07c201845ef80ff08f2060c03a8fab045e37341b490548307351470880610ce6384c8a78e0708f205a66d68157066605a207bc323006a3792033c06701ee0dec6b140f780c21d8c13f83fd00ce03dc01f8183044e0b8c04380951dd240cc6c642e38ce61e0c6b2422788de03fc2d78c0d17e2053417d8226830711bc03080ff082e2c2c14887db25563d1c6b0814b074d03de030876304fe0ff4033818301ee04bc1da8d57012a00e433982e2876b2f7c33d83c90b8a173c1908fcf1a7503de2d7854f029a05c407b42fb812a416a07bc061028a2ab45458c8901ee141c17d418380c21d8c20b8b0b052234dc3b180ff074e3eaa033c18300ce0f6c7238cc3197e01e403083fd04fa089c8098d94844f16bc23780ff029a089c0e78fbb00e9089e2a7814d02e211bc199817503562be453e8227052107261d38a08830703fc1da80671c8e39042d781c9030636520e4ce41006a12b4030814d028a01ec0ab81c703923fcc60f81f71d860fb2033c40d00ce01843b18145141226c40a6841680cf019c206c06107fa01e4339828f025e0e8414983f99e420e2c1eb406780c20fe42d78145029a2a8c0338aad0f361e345458aaf03563b0c60f406780c205341fe827f1516296c0d580f7183e019c29b43f980c2105c69b83fd0ec60e9a1dac3db0ec20ed42aa82f287b7417c71c43b58aaa018420b876507fa05141d3cc4515590e9626d85571de63c1a11bc3f9046e0b5214dcbc7012a0a6a17ec2fd20510e866b291a31b2d05a66a281691afd0d468048d7f1b2241046cb434f9c223d4c705433d85a22d7a120c14d1fe607247c48240866703fc2d7814d1fe61a947728e7104810bee5518a9f0b0e2aba0f5c25b08e1012e1a8834f009607aa179c4171411036629d853909a20362171cf111c75094e0a3904309c219ba113c2470931088e2a7849b2335086e1948dea84331fe42064205828a089a0dec6bb037a3aea0ffc4471fed07de00d84ae83a7134c530418f8502193c14e84b70c3234945098be720823d2c90d86a10432470c01883db0be904b6140867a816f01ac925805f00d602dc18b812d0b3a14cc5e78d2b0ef637ac279833509aa0182096c05f00d602dc899812d0eaa017c18b8e4902cb14fc79e41618cba197c19e41438e5a1ca4320412d80d619846c740fd96161e2c58440b7a0c23b746c7406b82c202dc0a1812d0b4a0c5c057806b0ef603f4030813f05c6104c2a7805f031e05942098a910ae21bc46c48b5b0a5a49740e98a28831f017c0c740fd862e02bc09680b719fe0b8c209814f151501ae2d2805f1c2610142c18d970a9e03f40308413027e30240cd8157031e01ac8589061245a38c2035c9f5152201ac3788d8916b649740e9c0c11669063e5b290611dba088a07ec05f1c2610142d28061082604fc604858f01fa27c45458b5d00d6) (ReplayFast.packedGroup 6 0x1c4117801d222a054425c82e505820a0416c85bb00d10b0600e803b00f200fc237911502a212e41728acb00d3140c33382c100d23c7a17ec07905f90406080803a8b6f1b7473545b380760b8a2d6cfcb055116a62a781a887731d841dc45a7854e01822d1d14f062116861d284ab0982063c243413382660ce217ec0270bf20bf205ac28b0169166e143806089b300ec20641bd825206f2116c49f04590486141812082d330840b4423784ee08da0a4c3fd029108662d2879e8093012410c4115851a04520acc19102b10cb637684d8817f303405f42258d8e0cb20a4c1490449165e0ec876e8a033b74785874b0aed13fe27f850108b2063c212459185c60b5c2a8818f0931163e141842d871a1a34216458b814e02ac7f9837e8b031264076840c885b10b40ba4007828a001c10a45718fb6004e4ee839300250c5e3ea806084370c5c10d43e3862e0f8a2b4c3171579156618b8d36867f0c5c19f4557862e33222a8c31717a5151618b8bd48a830c5c6604537862e392a299c31717b114c618b8c1a8a270c5c6614509862e32ea030c31700c1140618b8cb889ff0c5c65a44d7862e32a226ac317194d134e18b8dc489970c5c66244c7862e32f2262c3171949130618b8c2e895f0c5c62944ab862e30ca254c3171995129e18b8c34894b0c5c5fe4499862e347a246c3171bd9122618b8e40890f0c5c6e14481862e3842232c31708c9118e18b846288e30c5c6ff4461862e384a22cc3171c1d114e18b8c6e889f0c5c6354427862e31c2212c3171c8d107618b8cb6881b0c5c68943ed862e38ca1f2c3171c6d0f6e18b8db487b30c5c6ab43d5862e326a1e9c3171c750ed618b8d20874f0c5c72443a5862e369a1d0c3171b810dfe18b8d8c86f70c5c6944375862e36521b7c3171b2d0da618b8d7a86cf0c5c60c4363862e364a1a8c31719c50d3e18b8d9086730c5c6bf4333862e390a191c3171a290c7e18b8de486230c5c71f430f862e381a184c31719550c1618b8d1c85f70c5c67642e3862e341216bc31717ad0b4e18b8dde857b0c5c6e642b7862e33ea154c3171b3d0a6e18b8dea84ff0c5c6f74271862e3152136c3171ac9094e18b8d2e84a30c5c69d424b862e3582123c31717f1091618b8d5884830c5c66b423f862e358a119c3171a8908b62a78509213d089e18b803b1b4d045e2e281168433077c10c421d828a001a062c3290751001e19480cb018a10ac003819284331854154822c841f400c01d420d88ce321a0ffc26904a23a0a0f7c28d0cc2127c349876d185507ae0538ee083c30ff490941d78cc2056c146848f17623d640a6927502e2003c14689dd1d4240a410789ad07ca36c208fc46d08a618342c6811f0de9073e214814a839316bc2bd41318262166a0adc1db051a27740e0815b0726431a0bccfcb17c105de2a782fe82d31b242c0414b8d9201aa096c491162215da07fc0ef071903de23990150869036604c817301b1039e0f0826c81bf0504696912681b30ab453180170115034625c846717da1b1c3088e3d1dbe0cb205ac6c9060902be25c806d08da2fb2036c6c70c2212e43c1832d002a0adc2658edf0d72125c8d740678516269a032c515232d018e01c82d3043201b2009c1db13ba008c1ca8013063e091c814403b80760f64031403b8076018c012806700ca126201dc03b00c6019c68686ca8077018c7e8803b00be0bec20e80af00c6383c708836707c209fc0c140658c4e18cc78d8485250d00ee031802500ce11d401d84990c4e18cc78d8485206900ee0318d0d00ca018c68680671fa211d407f8025016a096c82385f321a6005c81a820d0076122424581790642191c3658d3700c204b40e282510d56105c741875307163e0a05ac0631a1a019c36580631fa2019c69b8d0d025a018423a80ff004a02d444f8f15045e18ec31980d91e0e166426d8e5d024237aa05ac0631fa234340968061016a391c6f587d50526037a05ac0631fa2019c69b8d0d025a105c148806108ea03fc01281c501a206e40db8c0d016a387c11786270c66476416c903501c20a4c242906681a31d9452e40b580c603fc650801700ce343423a8025038a303406c873703fd01a63ed83930169018e0688063083a01a40bb8be51c01034606880e700c601a42538177090e03dc22c84c081ef10745f28e0881cf018c20e806300d205dc18440d181ee01a603480631bfe47846a040af8ec61d9470a4069815e018c068806901ce127c2d7882109b6439c187406980d202be03180d100be47847718d4a80d3018c0688d4518e2019c20e81c5030e013485c8dcd04c2039c057805f00d2153c1ea40e780c60ce2068c0ff0296034403180e7004607ac7a9913b1a85052e068806301fe11640a5802303d6350c11391f48297116420e80671b9e1b2c8a78e0b186e372a068c06700c6107470883e10296383c0688e8b1b9a096c07f85af08f2411c41081791f8d03460318067083a38441f0814b1c1e05a436580ff1f5603420b4c45700c6019c20e8e1107c2052c7078d450d96453c0b48e068297052c3b3867709023a02073d13b06223a2c69a406380c6019c85c86cb01ce019c031914f04b6076c01180ff0b5e11e482380d902f318bc119406380c6039c0bbc067038a03fc2d7837f08f230320bac3292505018e18b80e708f2018c0bb806701fe)) (q (ReplayFast.packedGroup 6 0x71c1c9905c83f300140e7827f066611b4869928509b60e9c0a387612491073e002807d03f2073c00e41f9850a03b42e78df508c208e43c241cf800a404c1b7924d00c22f941d3401d803a0f4a088ce2f01a5035636c86e9072a035203ec20f00fa10340888bcf00c20514088807d041e103424e805f076a0adc1948283039e16cc8208a130646000c000846703f21a3406441cf841e044403e907f0819044608881cf03df19cc03041cf82221a5c134900309310446002826920060ed203ec20f00fa03b40888498822f44d47ac85768223073c03ec5b30ab208c414c8ea10852007403c836b05920d1c1ad828d03b619840888d5f052a0a7410784b700fa000408b83050b5e07bc83e9009029a0d4208bc4e12086045c0644299885200741344231885200741348295041e08c415b4295852a0a6480185b2853310a400e83b4852b10a400e82cb00760ed2134c03b0b220ed20cec19d0226036c60e42438a6e00b42444225812e126420f83b48447025c1da802d06450886269802d099108360ab822083e711641d08425074e193c14086750b8a021c1f2802506c6443426d889082ff0b4c1f68239005e014a087d1eb22a20f4a068c135021e042c1cf81571f660a3a01fc2d503e60a4c1a04005807e017c002804ba0260dd2002d01300c2001401f83630a7e1d9c2ce8f3c800b007427780050b5e126c01f805f08e62bc48db8437003217bc2ef8011009603447ed85771fce0a443328ffc81a3404c1b3404b803a126c2778473086e00448db85df0bde2bc400285af003200fc165831b1fb6409c2bb81270eaa018414391a306d20ca41578c991e6900fe002801d249a017c08080d1003a11cc002803b249a058c01f84b90c22399c8619208807f007400280d100f200ec926805f02c6027c01f804b00c20f8420b82910ec6273a025c01d08e60014068803b00f2009c13485f30872012c27984850916076c3e5829322ee0cb40ff40d1803a11cc068801d000a493402f810183aa1092068c01d05960c6c068801d000a49347e5810102c600fc0bf81d597ca01820bfc01d000a0b2c18d924d0622142414d82850f960a4c6d681570cd20c4c03085591d061d8c10d83c707163cd400d8011102a17bc21d4163817e0c12018c74b15d100162ac805f000a121c0188e73074100c6002803105f6017c2438079013a0074030828708e6050603084ef09363f9421a82a9209617142c7832903f600d602889da800b00c40028077096a3fe419f40058062017c00e80350282497c24c80050972083201ac03102c612d400e910f1ff200d41828223064500c6018801d1fa20e840a3805f1ce6121a018c1d50272017c0188005220e1222002d107000900c600e802508ea49ec26d8437090a321a002d27b0b3e14fc0b184b509ae131488784e309ba157400280310eb21f0c2c9865102fd075600e8fd1221e00d42d1419987ae0a4c79b419780be47aa0c1c41307c6270a057c0ed071e085201fc07909623d9a019c63322d5007602f803f23d6007401f80af006605461f280bf828e39ca019d01306fe013403c80bf013e00ca05fd01306fe16bc363854f029a199c15789a31d860e543eb805a815f007401f925f07b500fe01f80af0167417c21240af807e01e400e804d20260dd40578e57014600ce25a8033016502be65f8215015e0e3a051d25f090d01a61408182807f054400e803f01da12d474e845902da1f2c1888293032d00fe03c801d009a054403482cb014616c4249819908ae116c01f84b90c22113492f83a109c21d844fd8d01140501a60ea804d04860a5422b845b007e02fc03483a4817f12e43089167089a2fb43638225068a3b7c2d881050cca198c7bc8735017e190214ad1a720f20e82121c1d50332115c22d803f20ca02bc27c83a5247e11620ccd1a7074213d4030416d805612c47328dad088a0a6414a80d702d9065e25c86110f06005c90440b38b5e05342a786a51fe605c4761801501661b5c3c1850682db106493f845b1cf639e440e882104860fcc11e904482a300740b682cb02a243720b6c1d500f605b4076830f20261e0c19c80151fe6055c649416d8056404c8878057099202bc1d2407b80f2116c10a8e8b08a6113c646403fa4be1322019c1571ff1007601984990066007401f82cb02da0c8a01fc033003a0c8c1718035221e160417d4033803a00cc01f803b07b6441c1f6403f87da441c80183da80670074019803b00f600ec01f8227099205b67328151852604ce030855907f100fe09c9107007e0c3a019c01d200600cc03dc489220e121a019c01d0066156480184c9006a12c426084ab00f605b47328061050e1d8c2d685cf06520f2427b81fa806701e410a910708ca1fbc26284d7027201e47b391ed221e058c2d280330332065c1fb836d1d8101b688f836280d311642cf8132807f058c62f401d803a453c24c840d0a66151415b85cf20860c14034803f1d1637d42d7845709b605443c18e67088e41747db911280d3453c2a28533081a126407682fb00da0cfa00ecfcb003a1264206866700d20b0418284a109c2051c7f4853d0ec2157a160c49905c6404c1a8814d00c205143c1801521420f5a034cfcb003a00fe17d8391221d0076160803b00f200fc237911502a2007425c82e5197e01a2160c02300f200ec050803f08de) (q (ReplayFast.packedGroup 6 0x55405a831f06520a0c58040b58aaa025c0c3815d02aa0ab40b78393027a02ec07782cb030a2f1c4fb817b049a02d435f84930b6228520aec1870212298c0ef816f059606140ae8163097627dc1f3801d0301058e058834e8213017c04b85550176061c017802d136e04241e9415d80be061c0ab89f702ba039e1b7802d069d031e20f833281770c1405d905f081902ee0b18499060a028e2ce853f1a5a457a050c0170c5901b600184e107b1017602e845900060c1404b824a80bb0c14050807d0cda0b2c34b809d083a14245ef803b07ca11e41d091050b8a40d4242805d031a01b202ec03b07422f7c1f28139004a11e421d84db206a1214284841d007201cc07580fb0206149c063883b0c8e07cc053809300ba3a92050c00304960c14050807d084a0f9405d82cb00760e84051929b21720a6c165803b074200e409c847905260b440aa806104360f041c580d3002201cc07591fb043a29c205dc2cb00760e8411792b88147139c03040a19a1a109204ec003049501f613e806080f728bc51a8587145901e63cd8b7c80ef125c32e865f0cfa1742025c6610b51011e2098a6e8057028401d809e805303bc063401d86920d54023845c80373dac07386f480271364801840c800f3dac7fa4005886239d4065400380360074002829d000639fc82084c88007007401482790026001400d807905960284003804b03260bec1ed846f1426000c000855900c2062c544832917c6276a014c013000a007400d8fdf0551004e0ed801d003600140038a13208200a4015807709aa132426283230612135c011818f0042004c05140778056001400e82cb000e006c7ef84a718620bec2b885a08057001400e8f4b003601da002c005003600aa00ec00500360074015c19309a5007600d8193074a006c030801d0ce6121a00ec04b0295001e003801b003a497c1d2401d8056001400d8a1300f9001e003804b003a006c1ed80ef096e01e4026809d00f647ac364828b00561f2c70d805280f7001c02581ef0039001e00d8079009a027403d925f090e0c34154828b042a01840038283065201448ed407b883200ac00d807b050a37d42e78171027203bc02980bb201905c61428005220a134a03dc079042a001400d925f09a60aa425b82550512006c03c804d013a018414387cb137e0a4c028828913323bb4181404b80f6012c00d817103270e6c03041719a1a0bea0a0c4db24f501ee002801b005601ec0a0817101de064c13f84610472014a0c9c01b009601ec0b880ef028200ac24e90a5057a3f0422b803482e3001426990a50749050603d804b000a0bf2084c0ef093a3f0422b889501e300d413f407ba0fe012e00d807b0096078c24380a302121202025c07b0036121c0518481091a012c1418060814700147ef8536809701ec00285370036121c025848d096e47b42638541028e1554051849900c205540a080eb01e239fc150829f0fba1fd46b4849908ea10a4244846320ea11ac1788a5682831584162838c8147006c051407b809601ec002801b0167134c057d1bb00c101ee0258f9d00c1012e025807b000a02b60f783a680f700147e891b715e2171403d83b51f9a0ada03dc47300362bc4015807b221e0aa203dc01b00f23f4404e828500f501f692f84d280f7126c030814101de10b2025c01b090e10947e8849901de126c23980b3006b163c030401b80c201ec00d847300fa013403c80ad0096027c24080af1a562f3c24e83290506136c279842d02420cd401a404b803601ec83f8be5084a4934025410997761232059c48d1fca1092056c0ad214a01f2057c481179e0af203dc1ef01590126239849b0b5e46dc27785c50bbe17bc00c8ce50cf1006e00d80ad00fa013403c8049013e07bc00286cb03461202024c0af021203b400d807d00f6404c1ba814d0a9e05c4056877b0a26061c1658b7700f2085425b80050f963fe41498157079e03543528f0b072609340248a4f20ba014450d40af8036042405780ed016502be056807d09fe429474e848080f701ec03c807d009a02bc05684b71c9a120203dc07900fa013405780ad0056284c03d830e8213006c05681ef23d5006e05684b700fa006c0a390a50f960a4c084847121021b24860828b00ce0b4c0e8838b00c20a0c1948ffb0325042682f801b8212001403c9013038e16bc00d8309097e0d3c11680b6838f02b403e90a50296116200dc07d202602b42d7801b214a0ce40b6c6c9016d006e2d7849f015a12dc002807d17e2053419b909f00c21db43b58edd028a3fe40ab8ff3070a006c39785428213001403e8079087e404c25f810908b605b2084c9e507aa0f941bf849f0b5e053487385a909d21974084416d815a12dc03e8079042a1f2c14e845905de0ce2056c005038e00140b6853700fa073c05683d2839f34ac5e7907f09b609fc230806104720482056c00500fa05b429b81cf074e051c2ab929100561064270904321ba1f0c92482930e7616d43808ea10cb209fc3ec80ad03c9073e25489f3093e49342d7814d210e427c87383d30ed6136c2c688211a7a116c19941c7a0260dba0b6c005038e05b400e901306de493405f83a682db001403e80ed02da11820e3c0050666073c13f81f907a60014076807d009a01e404f84a913e6404c86e8e9d19260dbc14983a702ae07c42d7814d0d4a) (ReplayFast.packedGroup 6 0x342053c15d014e11c404b840d00c2036426d80ff07b5029e030827707b60fec06c84db07aa27940ae813b065203fc2068039026603ac1e08121075203241c5822f06fe029c23c807500e600440af83e50a9e13a42788125010211f20afc0d909b649ec1ed413380c20ca409d80ca81a311c433681328013151c953800901a103660b7815f06fe151c06c847123d605740308f27015631a40ab838b1eea0f4c7c6900701a20fb20afc55901b211c40b791eb02ba057c1ed817302e249d40a685af002a15ec7d887551f1a0f4a0b8d1eb1ce60f920b7c17106fe01840b78be507c905be0b783db00c205140a6817882e3151c06c817108e200cc206806104fa40141c589dd05a608e419483fd007d05e606c847100c209f4019840d02ba04640f082d282e304d4030416f81b211c40c5815e81b30f540ae817101b20f6c016841f07da47ac25d80b502d20f9206cc0d906fe05c40ae809902de47ac3278061050e04d40ae92a70172002442383ed041a44620b7c3a302b903660b8815d02f247ac0b780d907b505be0b8817923d605743bb83ed097605bc05a89f720e207041f2418b827e01820bcc41f0c9e0f6c0ae899507da349c92883e482e30f4c0b88179032d05c61e989e502ba05c40f483da82e305c41e941838b4a398a0b8c139032e3f2c169816300c1057e03e92b902be47ac019840d04720b4c202908105b5057e019840d030e0b2c052815d01de2adc8a183ed005e014c0af82d12535057e0ae914307da061c0ca819b02ae36841e98585200d000e001856882bb000c1ec415b80060dea0a5c00304d9043e001825281bb000c12840cd80060912036c00304810156001823e8077000c11940338066001402a805f17be025c01d83db027200cc02a800504ae055c04b805f17be11c401d8c5f07b5015606e8005012e00ec0aa8061000a00cc02a8bdf23d619cc1e94055a17201b406e8061024e015423c80cd0183030413f40cd893e0374093805500da018413e83fb000a025c01d814f0a9e0ca41e0814b0716146401f8599045e41ec0cd815701d60332060d281095e0422036c005012e00ec06e814f00aa00cc2538c3107b6134c0718bdf07c6104c3bd806b00da1a0c23c80c082130fec2d2877b043207b43af84e7051e066c3d08371052e309a06ec10f00aa01840268109000a03745ef866100aa001406e8bdf00c209f42ac810f093e00e4194814b023a15ec2bf85a90b3214f40ad8f7702ae024c149921882b70ca40028bdf006e106404b803b0072013425584d30966033c02b84831e4e02ac1d4865502ae059c0ba837901261eb4149823701e9052e0308005012e00ec3aa83e30791043e00280dd17be0154030827d0ab20134087827f051a046452c84e100b90466750828d02b602144d2410f80aa0374002809700762f7c026810f0552046441b805c8233127c88f83690a9e15fc3aa8218821f001406e90b917bd037602a8061000a025c01d8033009a0f6c1e983fb02320b4c011810f00ba0374190814984fa0a3c16e8293045e3a847c0925723d5043e85c810e82330154030804d06520374084c14900b9037603080550066001404b803b07b60fec13e855907820e2c1e487550af616647bb8157183e160c1bf4055800a025c019847117be118421381850076015419c83e3082601ac3bd90b908f20af4130806d0d060306058922d087a035478540b196ce2d5c2158b5a80db087c57f4055800a025c88f82268067322c0198055000a344401280971a1a11dc21b843b090a122c2e280b1057a123414080c100d902c62e28d0d000a34440128097007202c42138481050a03741618efd075a057a06ec005012e3434240910508c102c62e28005012e00ec13c80c10162134c88284868163171400280390212441425480dd0126055c0a582c703be2e9c01081190161052e0ab800502fa02c6058836e8213001401c851301ba024c0ab814b02fa04220a5c157000a144c06e8039058e077c5d3802102320426058837481bb00e415f82bb058d030600280390586095c87980c11df900ce02a8fd1000a34440128039009a017428484bd04ae199c23b843b006603061f7815e80db1234882827e8067344401280391dfa020406e803300e101567e88005012e00ec01c8f0708ea03ec6508637182d00ae03182a6800b000c00283d900da08fc08482330076094c7e884cf049500160018109005601b411f823305021294123800504a2173c6fa827b04da0154117824f03ea07ec0e884470a0603044cf86331341015623c8342800b000c08482330076094c036823f050200ac23c84a5048e008c0ed825b2526389c075810301f604e40028055220a09b4333918517723c7c030839307f6053c4d5405583b617142158f8100c20154167406d800601840848233007600ac12983fb00da092c7e883d902960a34128847908260c2c4f884e70d0608bc4f7807508560e5a0a5c00300c208cc13e818280db000c084803b00c2094c686806d045504260018109047e052c012849d076e11d47da85c5086e094426d820500c1052e0018109029608fa084c003021209442cd85e30006042412886750006193c0ae4109821204e403082850212058e1948cd482bb3f2c13641098006400c129405d80ba0e9a05ac0970aaa02ec0c39095051603bc09e810900c2)))) (q (q (ReplayFast.packedGroup 6 0x155c3b08b1f16c62e245bd833308060f3422084fd0f8a2e3c10b862b15b504960018097070e027c1658185097a03d408240c7818e01b208bc06d083e03fc199411380061bd47bc860b201503fe001809719ba002207ac00306920d540bd8c8481c3000c0bd8c5a81bb000c7528c848177000c1d3802d0621028e1d0841f074d027e0018063005a0924254409d80c600b4254406d8486000a033c143067501565198a310f1e289201fc2ad000500ee17f80028067106406784b3005e116c8a991b51e920fcc27d860109ca0c52002c1870b4a10143bd819b0f4203ac39885390a761344283835519fa1e245b2400380c2028c04e80bb00aa00140a58033013e000c278803f00761dec036827d07fa274414680e0807f3b0c76e878923d20d1419885a68067028c04e8055006616bc0b640038006028c04e8055093e00cc2d790e700c200fc13a828301ba198408b403f800600cc051809d0b5e0154030849f21ce056c2a380bb029604d402a900507160a2c033821f0ef602dc17689d08007028c04e8055093e00cc03680050076027c07a85af21ce000c030815b1dea02ac2a38157200a0e2c4ee80dd04720ca40ba8f7b007d03d603e803a80ab02ec0a581ef00a902ee02f8055017603747e5803b00c203360a2819907e902ee02f805501460274036828501760abc35380cd064e057424d80610ec6051419483c707163cd423984ef06ad02ee02f8055050a01b401d823905ba029e1fe80608147167429f80a300be01543b08f3c8147052c0f780550146417c0ae40098176003c17d85af00da00241da80bb01fe029c043840d0936003c17d80f521ce0df41a84009817603fc053806d010e103424d82e309320a0400782fb01ea193c08990e706a24a9c20d83230cee00240304113822602ea07ac0ff014e01b405d808701e9046e1f3811b030103fe0538499017601b415680ff00da02643f6914300da0264053858106a20c8c24d81251f0e0ed2092c547200d044e00785af05f503d6277840c814f03fc05382b700be14cc05d806d104e2f3c0eb8a9b00d5029e08982e300be003c17d80bb03c6018407a83fd024a361c151842f028a029c5414125876a1dec08cc1450652046207ac061024a103420c811305c609e400782fb0176127c02f83b50aa20b5c0f1814d06a202ac77a92a70652033c0ab81670caa0ea40ba813109b603ac3d6882d01ea0b342d7836106e2140419781fb00d61dec21580e9167e145c1f54125a49602ea08cca7923d229ba089c00f05f60e8c036410f8ef62bfa084c1d91d1103fe00782fa80db001403640e1a4260372065c0e100c1032618783390836315a044c0890f361e5457340c1808a3ba48cb8ccd20c5009e2f980271781029e26d81c88053029c110802d00520c42053c3a70052134a044cad50f1a2b4a019c0c9021d008650b8a9500a22922007c0610042029c04482e3030e00cc000800f056e01b46028224814f008404482e3001e0adc84a806c8113061c0198001001e008415b806d05960fec0438ea1008f0a4c14740338042003c15b80bb09363c9401084ef0175008600780210066011a031cbc7061100ce85c80050066061c5ef84ef0001011e00280970066061c277800117be00ae09f82bd00be0302010c187000a003c0158023007200cc023800117be076c1468020808f0c1c002402b8066136c115829a801f011c194813b0056078c0c3828300c602240a7800f014e4834217832f06ee0d1466a849900be1e246c482f915f5029e0238187005602240a7800f00c60a0c194813b00da0ffc0538cd50932017c111861702ae07b2053c2e905c22baa044c063008e0a0c194813b00da078c0448a5104be00ac0c382df05ea0bdc8a1800f040e088a044c13b241a10bc197833506ee0d1436c8e5907fe108a031c047065204ec01581e3030e0b8c05283fb001e053c4d482a31355011e09d8005030e00ac7e8800117be011c0a7800f0cc20ca40238187029e00147e8800117be127c2d48083010a00140c38fd100022f7c023814f0066158c04b826102220e2c1e08005030e025c1f14047800a061c0f180331b0e025c19480468057078c0c380bb000a00cc04b802b08b2017413b805f1b0e086c09d815505222942015c0bb028200ca007c13b005600147e8800117be017c007402b8a8a01b4299802b00c6017c24f8223097603fc2d48161014d018e1418163093100ae14181e305c60fec194802b0522270415189c280570b8c16b855100be04241da400f9fa20004065832903c600cc2788335012e0984023802b0066153c02385750072022c4e08267024a0a9c0078062805700cc2ba854f0382022408989a701a60044015404787c6011a07fc54f0976498c0e080cb844a021a064c00500da03bc09c818300c1014e0908060805320dc000402183a60082000c00107b603241e980a705a601f4099400187b6036426d800124f60f92000c0ff081a0f6c09c80ef01b2136c014800100a608bc065832124b20dfc06483d3014e0b4c1ea89e502ba057c1ca811902660b2c052858d0bc208248c78400826704cc0ae411982ba044c08c814882bf27740a4c41f23d504ce238841f212a47aa07fc3db014e0b4c06483d301b2136c030813902ba025c238802300720fec0ed814903d60082064c197014e0b4c0ae8fcb0586) (ReplayFast.packedGroup 6 0x2440014085811a000a041c17300050206040800280db020c00140658976000a02dc08500050116022800280ab4364001404980aa012451b879b145101263c68795144d00c641d8002805b3ea4001401f800e104a005c3af00161e5c3c8879d16e5002e00587950f362e92005cb6f0f1a2dc2003c003003e342c001801f204a000c00f80310396000c003800b005a007a018c003000e002c00f86c9005b209c24640078016012401885130202000c1568473003e02641658185000e00b2024c0030016007c02483a30a6d0126001800b003e001c02483a306e901260018f690016012420d80970012018401884c70a8247ac1c78821103a1c1c2e580cf063a454c30184fd09f61b540558ef5042205d407991c48093000c005801f07461222005c01f05960614076800b08fe106c1f6805b063e0a14024800b08360ccc02d831f050a194c188405b803e03b45dd83ec8017000c00f80070016016c413836880b7000c00f80ed00b6209c169405b97764aa413f400b800e002c1a792a90665002e142801f01da0b2c0c280070016193c95391c906fe01241b1400b8006001c04b8009005e0dbc05582110172002c1c5864d03a244ba018c0030746007e0018007003e015c0188221206627da018c003000e007c1be8056803f000c88f800700ca0dbc02f837524c60d3c07f800108e612b404b8009005e1b1c15c84bd0a620b2c0c286671d22016c2ff87f10892005c00884f90406007c0de80db0062126c1b181411a6100c6001803105fd019620f800700ca027c1ba406580061a5c04e80650976001c03680b502d20d8a036c003025601b204fc4b30ef616942ca406d99e20432032c697223e0192033d0f300050196001800701cd00b62d7849b09de46dc21b85df0bde00340088fdb011e2eac0964029800614ac032401f8692446a00ac0030a3a3e3a003c003005a007c0038061059606140b98099056200a482e8bab002a005c155402d800601841658185000e07a400f8173013200a401681cd0b32027c1d38673084a1b240358d2b02c2363c28f84f31d62110a016c003000e007c0308029059606140b980990562102c204835f008247c2014cbe50a11007e0018d27000f00a400f800700ce1b240164067803e001c014803f005b01b4016833301fe000424d847315e202ec078402d8006007c0038221005a031a01fd24b00d5001e001803f228602cc165818519a6185402284bb015e117439b801f0f12007423691970c1a00a419b809d016e019c10080e107020bd4003844b01ba03f458640b7800600fc30b815722860b2c0c28cd30c2a011425d80af08ba007c04e8029066e1b2417c80b70eaa018400381fd09a6471c24340b78006007c01f91430d920be405b82cb030a334c30a8045097602bc22e87370f1200a419b809d15f6001e165818500c20a1c141848d04b2001a070cd89031203762b681088167000c1568003059606146698615008a12ec057845d0e6e007c04e801d049a11b48cb850f00520cdc26d84ef09e202cc05b8389000e361a05bc00305d60c048a140b380020b2c0c284cd00cd007e001926300061b1c15c80290a9e007c4048ec31cc209ca00fc0030596061415c86c7025212f407a80290a9e007c059848b0d7a402c76186130c3e18a4139817d00cd02ce00181770051007e00180290a9e0bfc00180b305721b1c09484bd0052153c24586bd1d863a6c13980dd1d9a0e0405b801f0ae614d205bc00309160ae42a7856f134502ce00182cb030a0ae43638129097a03d434b80290a9e041c0518d891d8609cc0be85d9077a093439c80dd0ade159c1b080b3016e2c6c5ac8b6f15a62d1437e80e0816f0d8405b8b85169a2b8459280e18e660f4410b87c1105502de5a78ab1073a0182059c0b30f322c545918adf1696085c1cf82a5064902ce05986f90e662d042618b1719de20aa059cb19151a2d0c56883d10756085c1528efe8147300c051879b0f2e2da2051cb6b0f3a2e7a014c5b102da00a42498133013f14fc1ef8060813b02740014029800600a436388091d86027c17a9068813f05640014029800600a436386c9092604cc29f809f0442134c236919709661dec1ae409f800600a436386c9026602cc2d880a324f6334c23684db20e500a6001809f0b620b2c0c2802924c6334c23691970a0a1854057878906be1cdc0c440af80060b2c0c28345056a14a2014c09f0166124c2d882cb030a02dc014818918063b742db8e5f0e82044c1aa87151cd100a600185b1016e027c16581850e6a00a476180af1e163964089817d0dde0972057c8891d861cdc04f86eb0aa61d2407082b30a0e0374001806d04420b2c057841f0261037600187490596061425e900b0f02184c06e40bb8006025c00480ef044102be00184730c5200048058117044100a600187350b6202dc24980af16f211cc250845f0b2e12f401440af800616c424980b3145e02dc04b800900a22b5c500862b05ce1ae411080a380da02bc05140b380060ab405d86c70d9204141d380b30a6d041605d86c70d92041409984b30ef60492099c0a30849049627c849320210416001802d0d921b1c22a80c7044102ee00185b1012e041428d81250a5e465c11080bb016e02bc0364105892616c460181891cbe0d541a281048263000c8cb84930b620e9c26985370996)) (q (ReplayFast.packedGroup 6 0x740318271249639ec1ea401b800a129c0078005094e006c4db80628037492c0004005800a153c2a681152496007400d80050a9e018413e853d091e017c02d8037005e013c22d8369063e00ac793804500a60aa202dc0d906fe0b4c26d80c480a7055c0798084805f208440e8707003a09f420c804f09be0da413f84af252e4a9a00dc0050a9e03240a7801b0192003c05b854f00ae04bc01c801d0a7a123c2bd84db1e4e31a40ab838b012611ec149832105b601841f883ca8037017c0174005807e071403b805f093e06a402980b3000a006c2be802f9dba01ba00dc4ef093e004c06481a9001e02dc02f84d309e2136c0938575086217145d8801f0ef60a34030814b029e0cd4154832907822cd41c5843d245a0442002c01d00fa00fc0e28077093e00740d48053016613bc032801b0afa049c002800107da427c20d802f06fe01842a380ab07ea0a4c11d4005807e071403b849f0352019402980b309b613bc00d857d024e016c00e805f10423d2422b8333000a13240ac8061009e0c7a02dc01d0b8a18c431785ed086214e4075817e803700fc0e28077093e06a402980b30ed61a142ba8061003605144d2401b807e071403b849f0352014c05984f109d2016c00d40b380ca007401f805f093e15dc280868500de492c074806101b203ac13e919f06661dec55c806d13a1014e24f803f038a01dc0d484a300ca007402f84f900a615e42bb8501024e1d5434086852496018406c827d00de02cc026810103620ff413e8a1f1d1e2bda059c9c71396274421591530ef60cca037c01d00c209f401f868500be0324007814b003e043c2694053893e00fc0e280770352019426d84ef09d2142c287850700820d241aa80e5018e022c14980b30192003c0378075004608bc02982a8816703f4000882108b6132403080b301de03b207ec01d039a0fc41478060818f127c01f81c500ee06a402d806509d2141c1aa850d09e2017c3c480c701920504005876b0d0a006a063c49f007e071403b81a900ca13a4283805b01ca0d641a4850d0a1613bc26d81f709f2128c026812b01fa040c20d802f08b6031c1bf812f0a8e08ea081c49f0352019402f83ed069e10c42a38c690b8a0e2c78f8f6500e635f207ed15310420fb207dc07d003903e631e863b170103d600f89ec81e700fc02f849f00ca06d40e280770252188c3068511181603c60db800a809f05141948239009e07ec090842b218903b600e83fb13350296567879b15c1025e0438000809b01340524073809a025a004c073001101be037800880e301c4004407580ea0022073c2630011038612d800881bf11d400440dd81f6002206ac4790011033e08180088193083c0044025804a0022011c023001102460488008807300e40044077891601da063c58b0001000e032800281771b8406a40b981fe3bf205bc0e3003902760a8801c813709f400e4043808631fa037c03900dd01c601c807080ab03fc02a40138026000204cc0b7174d025607f84ec80e700e40394059801e121a01ac43d245a023200ec035003a07540764035809a003c0ad401d812a02ec0048035010e007404d80990a8e00bc055812f00be03c407080e7083202e406780c902161ea48f286551e9220740b3816b09f6180c3838379062a1ecc0f380f300b1007604a80bb015604bc00e8ea7022d007601a8087012a02ec06385af0a8e011403280ab025e127c02f80f101ba10640c292a7021619340ab81a90a9a152c04e80b701f20074094845d023e183439b858d0895031e2a38dd7018d025601a80870a9e025403281c0812b002401a808700be026c04c912d018e020c096812b029a42c40fb85af0ab20e1201ac0f5006a031c04a80bb03aa4934076409581be025407e40df81ea037c0768d2b09b6167409b40df812a03f492580f4812b03d404a80f10c9e12cc9538ef50836055c04c8117052611a48fc8132812b02540af80ba812b03d401a80c700be03740c28083016a052406a8017005a07fc04f403581ea025401a80ed0b3e14fc02f80fd027a1d842ae409581ea00d407680df01ea00d423980f101fa193c076800f009a061c052853f0b3e12cc9288113013100d6277800f01de126c792809508e600d203fc07f091905460ae917281a3021c0a88089810e47aa03fc09505360a048364007811201fa002c0070009030600380d08057001c01540038182000a031c06300050286050800282bf0df400140c9800e03220aec00717b5056e003822682b3075c0014123800e048a0a5c00707c503e607c80028137001c04d41499f62000a0a1c0071d3105060038cfc827f2dd4001413b800e2a6a09ac007160504ce61d800282630644001412d8dca000a043c003000e021a095d275000504a66698002824b3c4400141178c2e000a089d1ff000504368e9800282133ba400141079012000a082cf75000504060038ef6811f023c00140a5800e0292045c08b0005024e04980028087010c00140418082000a07fc4bd000503f6003848081eb001c23840f1800e1182076c00708b1039e003845281c3001c22740dd800e109a06dc0070d95031e00383a48177001c19c40b78576000a05ac2c3000502ce0038414815f001c207409f800e0a4204ec2bf00050266003830e812f001c13240398072000a04ac0070579024604a8002811b) (q (ReplayFast.packedGroup 6 0x1c858922d23d210f43c48f0b022e0d5437584070a0e006c53d8a8514760d9406b8dbc803706c40dc85348023000400780030022004c02f8007003648b48f4843d0f123c2c08b8a8d06aa1bac20381b10372141c074401b8006001c007801b038606dc135401b8006001c0078a8d001706e40054019814e0072003c00f000e00640d5801a803300040078007010200740018091034a06b40cf80830f72108431c8019003e01441df8a42803f2864508879b1429006654b8a810f362a4a003c001000e006402f87891e1648b48f4834d005202ec0a94019800e3b0c0828001001e007c0098091000e00743c48f0b245a036c8f4835308e61ba408b861b0c8a17142f980290372006411c807e803f00040038ec3003a16c42498807000a041491680db163a0cf400c4003801e01340014005801e017c02680048023000403580d0800f001c083862300a9001e0078005003e009401481b10372008c00380490c720042014c0010ab20074030925d07fa29bc54783bb0ec61d9452a821b051a1092012c005009a003a002c00100ba03240a38004803f00042ac8383003a003c030801f015e040492e81c307ba26f40128a7313ba08e42ce829a804b036c5518aad0f1a2aba00dc383244d004602880108033029456b401180322d540088b56803300645bd8795170500663c78078802f12541e1400f8032167400780fb002e006c00c802513a2051c4d289c90376270c3c78164804b017c8f48ec3006a1e248308edd090a0d145d880cb0d2204ec75c401b8002006400e801b016e16ac20285b101e9006e00780010b62124c4e440198002005c02f83a7001e00743bd807d00be087c4e8401780020064212801d0502003c4e6801701b5006605f800f002e036c29b877b14163b0c916906104dd005e01680170249004e00080d0801f156400789b104ea156400d8019003a036c009838b23ba018200dc5590032003c030876513661a144d84019801e007400c805f00c215641fe89ab00020e9c3bd91e913690066000800f084a018400081450ec60caa007c001000600740078019084a006c03080cd013d006e000800f0006006405684248033000400e828d00c2078414d400f803a01841fe80470002003c0aa8153010601840938275003a0234247811107164772007c001001e03fc0a98155010602d4046401381420492007c3b90002036c17940038006006409380c9000b0004002800f074214fc79e8f3f0ec2004c2ad8059004a037c1cc4019803a0014030855907fa2a1c064801e800b000406484928007000406485b08003000c00080050936021c04481ef07a5001600180010032036c2d78005009a007c0a589f080330004001801920c242c49168f1f013e09ba00cc01d0002000c00d80db005600bc01480191fca027404f806107fa2be400f81b7139900be09980030002036c043800509de13a41e983ed0ef62e745bf8441171a141c0fb850d00820d241ac86410c9206bc039402b8006000406d808708e6025c1e980290ef6142c2918525172a2e3403d8189174216243cb8ac71746068476d8aaf017a2cf200cc0190006000406d883f0056152c01840298006021c06c40198006021c1ea84ef08e60062011c02f08be1e6c3ca8ba28037000c396801b0dd61bbc2a58c890045006e39685ff0002000c00d8029010e00ac018808907a6193c3bd84b30d3d00c62779021042603da015c0030002021c18c89f313ca1dec2778b87167a030c55740298002000c06d401b80360074000800301b601841fe8029005e00ac00f402f88be2db43c68b6a8057053403080030002036c08081430342042430d86db0dd23b2c8a383b08053007403083fd0006000406d80870aea15940d480650136036401481430c36177c8db40298006062457c861f0766027a00dc72d092e1704335802309220004001820b0ee2006c38580db0a6a06240d9801e8047000c2bb84ef0b1a021c4f2401b8cd61244000800304161dc438580db0312007c080813f015e06cc1a4844a80231e345a840018022000c0438001093604c40338b9b0075004600180870022065c05a80c0802304c4277849b0b5e03fc00191b708e6177c2f780191fb602540ec8fe680133b0c08240058006021c009849b004a13bc06f8436800700142d7800301aa006c0088009005200aa008c00f003a004401182a9005e034c1498316805f0074071838b00c215640a5902a805700142d78003001e00fc015801b094e03540e280dd019e14b40188033005e01b408d81c08067198402f809904de3d943418d7c805f00142d78003001e129c067803f038a017c269877b2496000401580dd0062148428a80d5071642c41088057015202ec1c9813502963bac058402b800a16bc001800f094e00fc06a8039038a006c03a807101ba033c29080110062034c922808f01161a140ce811c8037001400185af001e00fc02f84d30ef60354925800101c2039c31982a900c2052c00f832f065204645978b2b0ad610ac5964003800a16bc9258001003a017c0268003003612ac26484d31cf639e411a8032800700142d7849f00ca11b40258002803700142cc801d01de04e40ee4005800a006c064800f094d006e002801b0a921cac394834b007e017c254806302760f543bd845b0246002c07c868508a1006e002801b0192) (ReplayFast.packedGroup 4 0x640008003082e001400e806104fa15640018755001e02441e2838b24262f940008003082e277414d400380c2007413e801d07fa3c4c009800b003a001c2398559001a00540e280db002e03fc00480030d561e0432384330079000e0018007001e03c41354009801e000c06d801d000e06e40d680090022007c168801b0c8e1ab45338a6b14d1006e30e8054802b002c239800f0006007400386490c96006c2ef81b90386005411486b508410036001800b00261564239800f0122003400d81b9037e008200dc003000e003c05181b7034d00360058473001e000c00381c501b6010c033800d0a7606c482e81a504d60fa4082400d8cce02d407f800f035a0434082800d1d8602e421d4017800211cc26d84eb002e036c1b9851300d2142200bc6c1202a192a009c5590002002c24e800f0006024400e8013002208e40138d2b0536136c208401380be002c003922d087a1e24785811706a61ba430d84730bd6191a005c001001e000c003801300be002c2ac8011245a47a421e87891e16045c1aa86eb080e141c00d8a4b149a1e6452140118006003c0038017037237ec525400b8ab200640018007001e004400f81b70015007e0018007001e108c0e1826a8023000400c80110e42003c0018091003a08d411e801300be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34870 : (runProg 6 (evenMask 217) (s34870,get4 s34870 0) p34870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 49] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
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
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h10 h38 h47 h56 h64 h74 h85 h94 h104 h108 h116 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u169 := (R Z3706 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u177 := (R Z3773 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s34870 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,(R (R Z4885 u8 8) u56 56),Z924,Z924⟩,⟨Z1623,Z6158,Z1623,Z1623⟩,⟨Z2606,Z7646,Z2606,Z2606⟩⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,⟨(R u6 Z1111 6),Z5138,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u37 Z1885 37),(R (R Z6501 u94 94) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2790⟩,⟨⟨(R u108 Z610 108),Z4428,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1247,Z5466,Z1247,Z1247⟩,⟨(R u108 Z2198 108),Z6819,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z773 u111 111),(R Z4696 u56 56),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u91 Z1426 91),Z5787,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2381,(R Z7343 u94 94),Z2381,Z2381⟩,Z3252⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3835,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z967 91),Z4980,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6302,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2677 116),(R Z7695 u94 94),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4188,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1168,Z5171,Z1168,Z1168⟩,⟨(R (R Z1957 u70 70) u104 104),Z6562,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,(R (R Z2829 u56 56) u183 183)⟩,⟨⟨(R Z668 u69 69),(R Z4500 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1307,Z5571,Z1307,Z1307⟩,⟨(R u108 Z2262 108),(R Z6861 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z806,(R (R Z4747 u8 8) u56 56),Z806,Z806⟩,⟨Z1505,(R Z5870 u56 56),Z1505,Z1505⟩,⟨(R u64 (R u47 Z2443 47) 64),Z7409,(R u64 (R u47 Z2443 47) 64),(R u64 (R u47 Z2443 47) 64)⟩,(R (R u64 (R Z3289 u56 56) 64) u192 192)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3980 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1013 u52 52),Z5072,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1773,Z6353,Z1773,Z1773⟩,⟨(R u116 Z2694 116),(R Z7773 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u10 Z475 10),Z4280,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1189 85),Z5237,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R (R Z2032 u38 38) u56 56) u168 168),(R Z6619 u104 104),(R (R (R Z2032 u38 38) u56 56) u168 168),(R (R (R Z2032 u38 38) u56 56) u168 168)⟩,Z2858⟩,⟨⟨(R u6 Z686 6),Z4564,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u27 Z1377 27),(R Z5659 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z7108,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z822,(R Z4800 u8 8),Z822,Z822⟩,⟨(R Z1521 u158 158),Z5974,(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨(R u121 Z2525 121),(R Z7462 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3536⟩⟩,⟨⟨⟨Z178,(R Z4040 u8 8),Z178,Z178⟩,⟨(R u116 Z1034 116),Z5102,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6450 u94 94),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u91 Z550 91),(R Z4356 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1230,(R Z5413 u56 56),Z1230,Z1230⟩,⟨(R u10 Z2135 10),Z6770,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u47 Z731 47),Z4628,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1394,Z5735,Z1394,Z1394⟩,⟨(R (R Z2355 u38 38) u174 174),(R Z7146 u104 104),(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,(R u64 Z3172 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4834 u8 8) u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1585 91),Z6021,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2571 116),Z7525,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,(R (R Z4899 u8 8) u56 56),Z931,Z931⟩,⟨Z1640,Z6245,Z1640,Z1640⟩,⟨(R Z2619 u52 52),Z7654,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨Z346,Z4144,Z346,Z346⟩,⟨(R u85 Z1122 85),Z5142,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1891 101),(R Z6509 u94 94),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2797⟩,⟨⟨Z621,Z4448,Z621,Z621⟩,⟨Z1251,(R Z5503 u56 56),Z1251,Z1251⟩,⟨(R u108 Z2250 108),(R Z6829 u94 94),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z778,(R Z4712 u56 56),Z778,Z778⟩,⟨Z1446,Z5821,Z1446,Z1446⟩,⟨(R u47 Z2389 47),(R Z7350 u94 94),(R u47 Z2389 47),(R u47 Z2389 47)⟩,(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R u91 Z980 91),Z5011,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1712,Z6310,Z1712,Z1712⟩,⟨(R u116 Z2681 116),(R (R Z7706 u94 94) u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4220,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 Z1175 85),Z5177,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1961 37),(R Z6571 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2836⟩,⟨⟨(R u10 Z672 10),Z4516,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u10 Z1324 10),Z5596,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2266 108),(R Z7060 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z810,(R Z4755 u8 8),Z810,Z810⟩,⟨Z1509,Z5894,Z1509,Z1509⟩,⟨Z2450,(R Z7434 u94 94),Z2450,Z2450⟩,Z3343⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3992 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1019 116),(R Z5084 u56 56),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1791 u163 163),Z6364,(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨(R u116 Z2698 116),(R Z7806 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R (R u10 (R Z484 u2 2) 10) u138 138),(R Z4300 u56 56),(R (R u10 (R Z484 u2 2) 10) u138 138),(R (R u10 (R Z484 u2 2) 10) u138 138)⟩,⟨Z1199,Z5341,Z1199,Z1199⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R Z6623 u104 104),(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168)⟩,(R u116 Z2898 116)⟩,⟨⟨(R u10 Z690 10),Z4580,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1381 91),Z5692,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2294 37),Z7115,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z826,(R Z4806 u8 8),Z826,Z826⟩,⟨(R Z1526 u158 158),Z5989,(R Z1526 u158 158),(R Z1526 u158 158)⟩,⟨Z2548,Z7502,Z2548,Z2548⟩,Z3564⟩⟩,⟨⟨⟨Z185,Z4060,Z185,Z185⟩,⟨(R u85 Z1073 85),Z5113,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u116 Z1847 116),Z6457,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z560,Z4376,Z560,Z560⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨(R u108 Z2144 108),Z6783,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u47 Z739 47),Z4648,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u27 Z1398 27),(R Z5747 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z7293,Z2367,Z2367⟩,Z3183⟩,⟨⟨Z892,(R Z4847 u8 8),Z892,Z892⟩,⟨(R u91 Z1592 91),Z6113,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2578 116),Z7537,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4910,Z935,Z935⟩,⟨(R (R Z1655 u94 94) u128 128),Z6254,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2626 116),(R Z7664 u104 104),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z350 u69 69),Z4163,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5147,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u101 Z1896 101),(R Z6528 u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2803⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z4468,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5507,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2254 108),(R Z6837 u94 94),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2976 121)⟩,⟨⟨Z787,Z4728,Z787,Z787⟩,⟨(R Z1473 u21 21),(R Z5847 u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R u47 Z2403 47) u175 175),(R Z7362 u104 104),(R (R u47 Z2403 47) u175 175),(R (R u47 Z2403 47) u175 175)⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z990,Z5040,Z990,Z990⟩,⟨(R (R (R Z1737 u2 2) u38 38) u162 162),(R Z6318 u104 104),(R (R (R Z1737 u2 2) u38 38) u162 162),(R (R (R Z1737 u2 2) u38 38) u162 162)⟩,⟨(R u116 Z2685 116),(R Z7730 u94 94),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4240 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1180,Z5190,Z1180,Z1180⟩,⟨(R u37 Z1971 37),Z6593,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2841⟩,⟨⟨(R u10 Z677 10),Z4532,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z5604 u56 56),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u108 Z2270 108),Z7079,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3052⟩,⟨⟨Z814,(R (R Z4764 u8 8) u56 56),Z814,Z814⟩,⟨Z1513,Z5930,Z1513,Z1513⟩,⟨(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z7441 u94 94),(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,Z3463⟩⟩,⟨⟨⟨Z161,(R Z4008 u8 8),Z161,Z161⟩,⟨Z1026,Z5089,Z1026,Z1026⟩,⟨Z1814,(R Z6370 u104 104),Z1814,Z1814⟩,(R u37 Z2706 37)⟩,⟨⟨(R u27 Z520 27),Z4316,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1206,Z5370,Z1206,Z1206⟩,⟨(R u121 Z2093 121),Z6733,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4596,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u91 Z1385 91),Z5710,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2320 101),(R Z7125 u94 94),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z830,(R Z4812 u8 8),Z830,Z830⟩,⟨(R u27 Z1564 27),Z5996,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2561,Z7510,Z2561,Z2561⟩,Z3570⟩⟩,⟨⟨⟨Z190,Z4080,Z190,Z190⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5117,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u116 Z1854 116),(R Z6464 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2771⟩,⟨⟨(R u10 Z577 10),Z4392,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1239,Z5443,Z1239,Z1239⟩,⟨(R u108 Z2155 108),Z6790,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2943 121)⟩,⟨⟨Z751,Z4664,Z751,Z751⟩,⟨(R u27 Z1402 27),Z5751,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,Z7298,Z2371,Z2371⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z901,(R (R Z4855 u8 8) u56 56),Z901,Z901⟩,⟨Z1606,(R Z6126 u94 94),Z1606,Z1606⟩,⟨(R u116 Z2582 116),(R Z7633 u94 94),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z945 27),Z4919,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6262 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2639,(R Z7688 u94 94),Z2639,Z2639⟩⟩,⟨⟨Z387,(R Z4176 u56 56),Z387,Z387⟩,⟨Z1156,Z5156,Z1156,Z1156⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6539 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2817⟩,⟨⟨Z656,Z4484,Z656,Z656⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5539,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2258 108),Z6853,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R Z4736 u8 8),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨Z1501,Z5851,Z1501,Z1501⟩,⟨Z2435,(R Z7400 u94 94),Z2435,Z2435⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1001,Z5057,Z1001,Z1001⟩,⟨Z1761,Z6326,Z1761,Z1761⟩,⟨(R u116 Z2690 116),(R Z7745 u104 104),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u10 Z463 10),Z4256,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1184,Z5214,Z1184,Z1184⟩,⟨(R u101 Z1996 101),(R Z6607 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2854⟩,⟨⟨(R u10 (R u6 Z682 6) 10),Z4548,(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨(R u27 Z1364 27),Z5616,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2274 108),Z7086,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3105⟩,⟨⟨Z818,(R Z4776 u8 8),Z818,Z818⟩,⟨Z1517,Z5966,Z1517,Z1517⟩,⟨(R u57 Z2499 57),(R Z7453 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3509⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u132 132),(R Z4028 u8 8),(R (R Z165 u2 2) u132 132),(R (R Z165 u2 2) u132 132)⟩,⟨(R u116 Z1030 116),Z5093,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1819,Z6390,Z1819,Z1819⟩,(R Z2722 u21 21)⟩,⟨⟨(R u91 Z541 91),Z4332,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),Z5400,(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,⟨Z2112,Z6746,Z2112,Z2112⟩,(R u121 Z2931 121)⟩,⟨⟨Z725,Z4612,Z725,Z725⟩,⟨(R u91 Z1390 91),Z5723,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2345,(R Z7137 u104 104),Z2345,Z2345⟩,Z3166⟩,⟨⟨(R u65 Z859 65),(R Z4827 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),(R Z6000 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2565 u52 52),(R Z7519 u94 94),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3577⟩⟩,⟨⟨⟨Z300,Z4100,Z300,Z300⟩,⟨(R u6 Z1107 6),Z5126,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6494 u94 94),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R (R Z2778 u38 38) u182 182)⟩,⟨⟨(R u108 Z598 108),(R Z4408 u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1243,(R Z5460 u56 56),Z1243,Z1243⟩,⟨Z2170,Z6797,Z2170,Z2170⟩,(R u57 Z2947 57)⟩,⟨⟨Z758,(R Z4680 u56 56),Z758,Z758⟩,⟨(R u91 Z1422 91),(R Z5770 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2377,Z7305,Z2377,Z2377⟩,Z3211⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R Z4867 u8 8),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨Z1617,(R Z6138 u104 104),Z1617,Z1617⟩,⟨Z2586,(R Z7640 u94 94),Z2586,Z2586⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3721,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,(R Z4887 u8 8),Z925,Z925⟩,⟨(R u64 Z1625 64),Z6234,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2613,Z7649,Z2613,Z2613⟩⟩,⟨⟨Z335,Z4124,Z335,Z335⟩,⟨(R u6 Z1112 6),Z5139,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R Z6502 u94 94) u104 104),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,Z2792⟩,⟨⟨(R u108 Z611 108),Z4432,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1248,Z5481,Z1248,Z1248⟩,⟨(R u108 Z2200 108),Z6820,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z774 u111 111),Z4700,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u91 Z1427 91),Z5788,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u47 Z2385 47),(R Z7344 u94 94),(R u47 Z2385 47),(R u47 Z2385 47)⟩,(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z971 91),Z5003,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6305 u94 94),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2678 116),(R (R Z7697 u94 94) u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z404 u104 104),Z4192,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1169 u21 21),(R Z5174 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1958,Z6564,Z1958,Z1958⟩,(R (R Z2830 u56 56) u183 183)⟩,⟨⟨(R Z669 u69 69),Z4504,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1318,(R Z5581 u56 56),Z1318,Z1318⟩,⟨(R u108 Z2263 108),Z6871,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z807,(R Z4751 u8 8),Z807,Z807⟩,⟨Z1506,(R Z5871 u56 56),Z1506,Z1506⟩,⟨(R u47 Z2444 47),(R Z7423 u94 94),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3984 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1014 u52 52),Z5077,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1786 u163 163),(R Z6357 u94 94),(R Z1786 u163 163),(R Z1786 u163 163)⟩,⟨(R u116 Z2695 116),(R Z7774 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u10 Z478 10),Z4284,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1190 85),Z5276,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),(R Z6620 u104 104),(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,(R u116 Z2886 116)⟩,⟨⟨Z687,Z4568,Z687,Z687⟩,⟨(R u91 Z1378 91),Z5660,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z7109,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R u121 Z3136 121)⟩,⟨⟨Z823,(R Z4802 u8 8),Z823,Z823⟩,⟨(R Z1522 u158 158),Z5981,(R Z1522 u158 158),(R Z1522 u158 158)⟩,⟨Z2537,(R Z7465 u104 104),Z2537,Z2537⟩,Z3538⟩⟩,⟨⟨⟨Z179,(R Z4044 u8 8),Z179,Z179⟩,⟨(R u116 Z1035 116),Z5105,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1840 u44 44),(R Z6452 u94 94),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u91 Z554 91),Z4360,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1231,Z5415,Z1231,Z1231⟩,⟨(R u10 Z2136 10),(R Z6771 u104 104),(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u47 Z733 47),(R Z4636 u56 56),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u27 Z1395 27),Z5736,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,(R Z7149 u104 104),Z2362,Z2362⟩,(R u64 Z3173 64)⟩,⟨⟨Z883,(R Z4836 u8 8),Z883,Z883⟩,⟨(R u91 Z1586 91),Z6022,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2573,Z7529,Z2573,Z2573⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z3775,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨Z932,(R (R Z4900 u8 8) u56 56),Z932,Z932⟩,⟨Z1649,(R Z6249 u94 94),Z1649,Z1649⟩,⟨(R u116 Z2621 116),Z7657,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z347 u69 69),Z4148,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1125 85),(R Z5144 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1892 101),(R Z6522 u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2800⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R Z4456 u56 56),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1252,(R Z5504 u56 56),Z1252,Z1252⟩,⟨(R u108 Z2251 108),(R Z6830 u94 94),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z780,(R Z4716 u56 56),Z780,Z780⟩,⟨Z1447,Z5829,Z1447,Z1447⟩,⟨(R u47 Z2392 47),(R Z7351 u94 94),(R u47 Z2392 47),(R u47 Z2392 47)⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z982 91),Z5020,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1726,Z6313,Z1726,Z1726⟩,⟨(R u116 Z2682 116),(R (R Z7709 u94 94) u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4224,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1176 85),(R Z5187 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1962 37),(R Z6572 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2837⟩,⟨⟨(R u6 Z673 6),Z4520,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1329,Z5598,Z1329,Z1329⟩,⟨(R u108 Z2267 108),Z7068,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z811,(R Z4757 u8 8),Z811,Z811⟩,⟨Z1510,(R Z5910 u94 94),Z1510,Z1510⟩,⟨(R u64 Z2451 64),(R Z7435 u94 94),(R u64 Z2451 64),(R u64 Z2451 64)⟩,Z3432⟩⟩,⟨⟨⟨Z139,(R Z3996 u8 8),Z139,Z139⟩,⟨Z1021,Z5085,Z1021,Z1021⟩,⟨Z1799,Z6365,Z1799,Z1799⟩,⟨(R u116 Z2699 116),(R Z7815 u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R (R u10 (R Z485 u2 2) 10) u138 138),Z4304,(R (R u10 (R Z485 u2 2) 10) u138 138),(R (R u10 (R Z485 u2 2) 10) u138 138)⟩,⟨Z1201,Z5352,Z1201,Z1201⟩,⟨(R u57 Z2067 57),(R Z6624 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z2909 u104 104) u128 128)⟩,⟨⟨(R u6 Z691 6),Z4584,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u91 Z1382 91),(R Z5702 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),Z7116,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z827,(R Z4807 u8 8),Z827,Z827⟩,⟨(R u27 Z1554 27),Z5990,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2551,Z7503,Z2551,Z2551⟩,Z3566⟩⟩,⟨⟨⟨Z186,Z4064,Z186,Z186⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5114,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1848,(R Z6461 u104 104),Z1848,Z1848⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z565,Z4380,Z565,Z565⟩,⟨Z1236,Z5432,Z1236,Z1236⟩,⟨(R u108 Z2145 108),Z6784,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u47 Z740 47),Z4652,(R u47 Z740 47),(R u47 Z740 47)⟩,⟨(R u27 Z1399 27),(R Z5748 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,Z7295,Z2368,Z2368⟩,Z3192⟩,⟨⟨Z894,(R Z4849 u8 8),Z894,Z894⟩,⟨(R u91 Z1596 91),Z6114,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2579 116),(R Z7540 u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,Z4911,Z936,Z936⟩,⟨(R (R Z1656 u94 94) u128 128),Z6257,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2627 116),(R Z7665 u104 104),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z352 u69 69),Z4164,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1148,Z5150,Z1148,Z1148⟩,⟨(R u101 Z1898 101),Z6534,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2804⟩,⟨⟨Z647,Z4472,Z647,Z647⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5508,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2255 108),(R Z6840 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z796,Z4732,Z796,Z796⟩,⟨(R u85 Z1487 85),(R Z5848 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R u47 Z2404 47) u175 175),(R Z7371 u104 104),(R (R u47 Z2404 47) u175 175),(R (R u47 Z2404 47) u175 175)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3862,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,Z5041,Z992,Z992⟩,⟨Z1755,(R Z6319 u104 104),Z1755,Z1755⟩,⟨(R u116 Z2686 116),(R Z7733 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4244,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1181,Z5191,Z1181,Z1181⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6594,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,Z2842⟩,⟨⟨(R u10 Z678 10),Z4536,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R Z1357 u74 74),Z5606,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2271 108),Z7080,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z815,(R Z4766 u8 8),Z815,Z815⟩,⟨Z1514,Z5957,Z1514,Z1514⟩,⟨(R u57 Z2490 57),(R Z7442 u94 94),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3479⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R Z4012 u8 8),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1027,Z5090,Z1027,Z1027⟩,⟨Z1815,(R Z6371 u104 104),Z1815,Z1815⟩,(R u37 Z2708 37)⟩,⟨⟨(R u27 Z522 27),Z4320,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1212,Z5371,Z1212,Z1212⟩,⟨(R u121 Z2100 121),(R Z6737 u94 94),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z4600,(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u91 Z1387 91),(R Z5713 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2322 101),(R Z7126 u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3155⟩,⟨⟨(R u1 Z833 1),(R Z4817 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1565 27),(R Z5997 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2562 u52 52),(R Z7512 u94 94),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3572⟩⟩,⟨⟨⟨Z191,Z4084,Z191,Z191⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5120,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6469,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R (R (R Z2774 u38 38) u56 56) u182 182)⟩,⟨⟨(R u10 Z579 10),Z4396,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1240,Z5452,Z1240,Z1240⟩,⟨(R u108 Z2157 108),Z6791,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2944 121)⟩,⟨⟨Z752,Z4668,Z752,Z752⟩,⟨(R u27 Z1403 27),Z5752,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2373,(R Z7299 u104 104),Z2373,Z2373⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R (R Z904 u2 2) u146 146),(R Z4857 u8 8),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨Z1608,Z6130,Z1608,Z1608⟩,⟨(R u116 Z2583 116),(R Z7634 u94 94),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z947 27),Z4920,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6264 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,(R (R Z7689 u94 94) u104 104),Z2646,Z2646⟩⟩,⟨⟨Z396,Z4180,Z396,Z396⟩,⟨Z1157,Z5163,Z1157,Z1157⟩,⟨(R u101 Z1936 101),(R Z6540 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2821⟩,⟨⟨Z660,Z4488,Z660,Z660⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5540,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2259 108),Z6854,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R Z4740 u8 8),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1502,Z5852,Z1502,Z1502⟩,⟨(R u47 Z2437 47),Z7401,(R u47 Z2437 47),(R u47 Z2437 47)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,Z5062,Z1003,Z1003⟩,⟨Z1762,Z6338,Z1762,Z1762⟩,⟨(R u116 Z2691 116),(R Z7746 u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u10 Z469 10),Z4264,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u85 Z1186 85),Z5215,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1997 101),(R Z6608 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2855⟩,⟨⟨(R u10 Z683 10),Z4552,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1367 27),Z5637,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2275 108),(R Z7087 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z819,(R Z4777 u8 8),Z819,Z819⟩,⟨Z1518,Z5969,Z1518,Z1518⟩,⟨(R Z2511 u177 177),Z7455,(R Z2511 u177 177),(R Z2511 u177 177)⟩,Z3510⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),(R Z4032 u8 8),(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,⟨(R u116 Z1031 116),(R Z5098 u56 56),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1822,Z6393,Z1822,Z1822⟩,(R u101 Z2729 101)⟩,⟨⟨(R u91 Z544 91),Z4336,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),Z5401,(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,⟨Z2117,Z6764,Z2117,Z2117⟩,(R u121 Z2932 121)⟩,⟨⟨Z726,Z4616,Z726,Z726⟩,⟨(R u91 Z1391 91),Z5724,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2351 u38 38) u174 174),Z7139,(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,Z3167⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4828 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1572 27),Z6005,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2567 u52 52),(R Z7520 u94 94),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3578⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z4108 u56 56),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨Z1108,Z5127,Z1108,Z1108⟩,⟨(R u37 Z1879 37),(R Z6495 u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R (R Z2779 u38 38) u56 56) u182 182)⟩,⟨⟨(R u108 Z600 108),Z4412,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1244,Z5461,Z1244,Z1244⟩,⟨(R u47 Z2181 47),(R Z6798 u104 104),(R u47 Z2181 47),(R u47 Z2181 47)⟩,(R u57 Z2948 57)⟩,⟨⟨Z761,Z4684,Z761,Z761⟩,⟨(R u91 Z1423 91),Z5772,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2378,(R Z7312 u104 104),Z2378,Z2378⟩,(R u64 (R u47 Z3219 47) 64)⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R Z4869 u8 8),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨Z1620,(R Z6139 u104 104),Z1620,Z1620⟩,⟨Z2587,(R Z7641 u94 94),Z2587,Z2587⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,(R Z4888 u8 8),Z927,Z927⟩,⟨(R u64 Z1626 64),Z6236,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2616 u52 52),Z7650,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z336,Z4128,Z336,Z336⟩,⟨(R u6 Z1114 6),Z5140,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u101 Z1889 101),(R (R Z6503 u94 94) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2794⟩,⟨⟨(R Z612 u74 74),Z4436,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1249,Z5487,Z1249,Z1249⟩,⟨(R u108 Z2205 108),(R Z6821 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z775 u111 111),Z4704,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u91 Z1428 91),(R Z5812 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u47 Z2386 47),(R (R Z7345 u94 94) u104 104),(R u47 Z2386 47),(R u47 Z2386 47)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z977 91),Z5005,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6306 u94 94),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2679 116),(R Z7699 u94 94),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4204,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R Z1170 u21 21),Z5175,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1959 37),(R Z6569 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R Z2831 u56 56) u183 183)⟩,⟨⟨(R Z670 u69 69),Z4508,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u10 Z1319 10),(R Z5582 u56 56),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2264 108),Z7053,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z808,(R Z4753 u8 8),Z808,Z808⟩,⟨Z1507,Z5872,Z1507,Z1507⟩,⟨(R u64 (R u47 Z2445 47) 64),Z7424,(R u64 (R u47 Z2445 47) 64),(R u64 (R u47 Z2445 47) 64)⟩,Z3340⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3988 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1016,Z5078,Z1016,Z1016⟩,⟨(R Z1787 u163 163),(R Z6358 u94 94),(R Z1787 u163 163),(R Z1787 u163 163)⟩,⟨(R u116 Z2696 116),Z7784,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),Z4288,(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨Z1193,Z5297,Z1193,Z1193⟩,⟨(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168),(R Z6621 u104 104),(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2034 u8 8) u38 38) u56 56) u168 168)⟩,Z2889⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z4572,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨(R u91 Z1379 91),Z5661,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z7110 u104 104),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,(R u121 Z3137 121)⟩,⟨⟨Z824,(R Z4803 u8 8),Z824,Z824⟩,⟨(R Z1524 u158 158),Z5982,(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨Z2541,(R Z7466 u104 104),Z2541,Z2541⟩,Z3539⟩⟩,⟨⟨⟨Z180,(R Z4048 u8 8),Z180,Z180⟩,⟨Z1036,(R Z5111 u56 56),Z1036,Z1036⟩,⟨(R (R Z1843 u44 44) u52 52),Z6454,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u91 Z557 91),Z4364,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1232,Z5416,Z1232,Z1232⟩,⟨(R u10 Z2137 10),Z6779,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u47 Z734 47),Z4640,(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u27 Z1396 27),Z5737,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,(R Z7150 u104 104),Z2365,Z2365⟩,(R u64 Z3174 64)⟩,⟨⟨Z885,(R Z4838 u8 8),Z885,Z885⟩,⟨(R u91 Z1590 91),Z6105,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2574,(R Z7531 u104 104),Z2574,Z2574⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R Z4902 u8 8),Z933,Z933⟩,⟨(R Z1653 u94 94),(R Z6250 u94 94),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2623 116),Z7658,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z348 u69 69),Z4152,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1128 85),Z5145,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1894 101),(R Z6524 u94 94),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2801⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4460,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1253,(R Z5505 u56 56),Z1253,Z1253⟩,⟨(R u108 Z2252 108),(R (R Z6831 u94 94) u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2974 121)⟩,⟨⟨Z783,(R Z4720 u56 56),Z783,Z783⟩,⟨(R Z1469 u21 21),(R Z5834 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u47 Z2398 47),(R Z7354 u104 104),(R u47 Z2398 47),(R u47 Z2398 47)⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,(R Z5032 u56 56),Z985,Z985⟩,⟨(R (R (R Z1734 u2 2) u38 38) u162 162),Z6314,(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R (R Z1734 u2 2) u38 38) u162 162)⟩,⟨(R u116 Z2683 116),(R (R Z7710 u94 94) u104 104),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4228,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1177 85),(R Z5188 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6577,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,Z2839⟩,⟨⟨Z674,Z4524,Z674,Z674⟩,⟨Z1348,Z5599,Z1348,Z1348⟩,⟨(R u108 Z2268 108),Z7073,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z812,(R Z4758 u8 8),Z812,Z812⟩,⟨Z1511,(R Z5922 u104 104),Z1511,Z1511⟩,⟨(R u64 Z2455 64),(R (R Z7436 u94 94) u104 104),(R u64 Z2455 64),(R u64 Z2455 64)⟩,Z3433⟩⟩,⟨⟨⟨Z141,(R Z4000 u8 8),Z141,Z141⟩,⟨(R u116 Z1022 116),Z5086,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1812,Z6366,Z1812,Z1812⟩,Z2700⟩,⟨⟨Z512,Z4308,Z512,Z512⟩,⟨Z1202,Z5366,Z1202,Z1202⟩,⟨(R u57 Z2070 57),Z6666,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2915 57)⟩,⟨⟨Z701,Z4588,Z701,Z701⟩,⟨(R u91 Z1383 91),(R Z5703 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),(R Z7118 u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z828,(R (R Z4809 u8 8) u56 56),Z828,Z828⟩,⟨(R u27 Z1558 27),Z5993,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2558,(R Z7504 u104 104),Z2558,Z2558⟩,Z3568⟩⟩,⟨⟨⟨Z188,Z4068,Z188,Z188⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5115,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6462 u104 104),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2753⟩,⟨⟨(R u10 Z567 10),Z4384,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1237,Z5441,Z1237,Z1237⟩,⟨Z2148,(R Z6785 u104 104),Z2148,Z2148⟩,(R u121 Z2941 121)⟩,⟨⟨(R u47 Z742 47),Z4656,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u27 Z1400 27),(R Z5749 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2369,(R Z7296 u94 94),Z2369,Z2369⟩,Z3201⟩,⟨⟨Z896,(R Z4852 u8 8),Z896,Z896⟩,⟨(R u91 Z1597 91),Z6122,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2580 116),(R Z7543 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z938 27),Z4914,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z1657 u128 128),Z6258,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2630 116),Z7675,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z384,Z4167,Z384,Z384⟩,⟨Z1154,(R Z5153 u56 56),Z1154,Z1154⟩,⟨(R u101 Z1899 101),Z6536,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2805⟩,⟨⟨Z650,Z4476,Z650,Z650⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5529,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2256 108),(R Z6848 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R Z4733 u8 8),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨(R u85 Z1493 85),(R Z5849 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R u47 Z2406 47) u175 175),(R Z7374 u104 104),(R (R u47 Z2406 47) u175 175),(R (R u47 Z2406 47) u175 175)⟩,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z995,(R Z5053 u56 56),Z995,Z995⟩,⟨Z1759,(R Z6320 u104 104),Z1759,Z1759⟩,⟨(R u116 Z2687 116),Z7735,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R Z455 u74 74),Z4248,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1182,Z5192,Z1182,Z1182⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z6605 u104 104),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,Z2850⟩,⟨⟨(R u6 Z679 6),(R Z4540 u56 56),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R (R Z1358 u74 74) u94 94),Z5607,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨(R u108 Z2272 108),Z7083,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z816,(R Z4767 u8 8),Z816,Z816⟩,⟨Z1515,Z5958,Z1515,Z1515⟩,⟨(R u57 Z2493 57),(R Z7445 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3483⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),(R Z4016 u8 8),(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨(R u116 Z1028 116),Z5091,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1817,(R Z6372 u104 104),Z1817,Z1817⟩,(R u37 Z2712 37)⟩,⟨⟨(R u27 Z524 27),Z4324,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1222 u8 8) u152 152),Z5372,(R (R Z1222 u8 8) u152 152),(R (R Z1222 u8 8) u152 152)⟩,⟨(R u121 Z2102 121),Z6739,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z4604,(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R u91 Z1388 91),Z5715,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,Z7128,Z2329,Z2329⟩,Z3158⟩,⟨⟨(R u1 Z840 1),(R (R Z4822 u8 8) u56 56),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1566 27),(R Z5998 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2563 u52 52),(R Z7513 u94 94),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3574⟩⟩,⟨⟨⟨Z192,Z4088,Z192,Z192⟩,⟨Z1095,(R Z5123 u56 56),Z1095,Z1095⟩,⟨(R u108 Z1859 108),Z6488,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R (R Z2776 u38 38) u56 56) u182 182)⟩,⟨⟨(R Z590 u44 44),Z4400,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1241,Z5453,Z1241,Z1241⟩,⟨Z2160,(R Z6795 u94 94),Z2160,Z2160⟩,(R u121 Z2945 121)⟩,⟨⟨Z753,Z4672,Z753,Z753⟩,⟨(R u27 Z1404 27),Z5760,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,Z7301,Z2374,Z2374⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R Z4858 u8 8),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u64 Z1615 64),Z6134,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2584,(R (R Z7635 u94 94) u104 104),Z2584,Z2584⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z954 27),Z4922,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6293,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2674 116),(R Z7691 u94 94),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4184,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1158,Z5165,Z1158,Z1158⟩,⟨(R u101 Z1937 101),Z6546,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2824⟩,⟨⟨(R Z665 u69 69),Z4492,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5568 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2260 108),(R Z6857 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z804,(R Z4741 u8 8),Z804,Z804⟩,⟨Z1503,(R Z5865 u56 56),Z1503,Z1503⟩,⟨(R u64 (R u47 Z2438 47) 64),Z7402,(R u64 (R u47 Z2438 47) 64),(R u64 (R u47 Z2438 47) 64)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3976 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,Z5065,Z1006,Z1006⟩,⟨Z1763,Z6341,Z1763,Z1763⟩,⟨(R u116 Z2692 116),Z7756,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u10 Z471 10),Z4272,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u85 Z1187 85),Z5216,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2000 101),(R Z6617 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2856⟩,⟨⟨(R u10 Z684 10),Z4556,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1368 27),(R Z5649 u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2276,Z7093,Z2276,Z2276⟩,(R u57 Z3111 57)⟩,⟨⟨Z820,(R Z4783 u8 8),Z820,Z820⟩,⟨Z1519,Z5970,Z1519,Z1519⟩,⟨(R u121 Z2516 121),Z7458,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3512⟩⟩,⟨⟨⟨Z172,(R (R Z4035 u8 8) u56 56),Z172,Z172⟩,⟨Z1032,Z5100,Z1032,Z1032⟩,⟨Z1825,Z6394,Z1825,Z1825⟩,(R u101 Z2732 101)⟩,⟨⟨(R u91 Z546 91),Z4344,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),Z5402,(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,⟨(R u10 Z2124 10),(R Z6768 u94 94),(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u47 Z728 47),Z4620,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u91 Z1392 91),(R Z5728 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2353 u38 38) u174 174),Z7142,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u65 Z866 65),(R Z4832 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z6006,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2568 116),Z7522,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3579⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z4112,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R u6 Z1109 6),Z5131,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u37 Z1880 37),(R Z6496 u94 94),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2781⟩,⟨⟨Z608,Z4416,Z608,Z608⟩,⟨Z1245,Z5462,Z1245,Z1245⟩,⟨(R u47 Z2188 47),Z6804,(R u47 Z2188 47),(R u47 Z2188 47)⟩,(R u57 Z2949 57)⟩,⟨⟨Z764,Z4688,Z764,Z764⟩,⟨(R u91 Z1424 91),Z5773,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2379,(R Z7332 u94 94),Z2379,Z2379⟩,(R u64 Z3220 64)⟩,⟨⟨Z913,(R Z4876 u8 8),Z913,Z913⟩,⟨(R u64 Z1621 64),(R Z6140 u104 104),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2592,Z7643,Z2592,Z2592⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3724,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,(R (R Z4898 u8 8) u56 56),Z930,Z930⟩,⟨Z1627,Z6237,Z1627,Z1627⟩,⟨(R Z2618 u52 52),(R Z7652 u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z343,Z4140,Z343,Z343⟩,⟨(R u6 Z1115 6),Z5141,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1890 101),(R (R Z6504 u94 94) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2795⟩,⟨⟨Z618,Z4444,Z618,Z618⟩,⟨Z1250,Z5493,Z1250,Z1250⟩,⟨(R Z2222 u111 111),Z6827,(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u57 Z2954 57)⟩,⟨⟨Z777,Z4708,Z777,Z777⟩,⟨(R u91 Z1430 91),(R Z5813 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2388 47),(R Z7347 u94 94),(R u47 Z2388 47),(R u47 Z2388 47)⟩,(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z979 91),Z5010,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6308 u94 94),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2680 116),(R Z7702 u94 94),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z406,Z4212,Z406,Z406⟩,⟨Z1173,Z5176,Z1173,Z1173⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z6570 u104 104),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R Z2832 u183 183)⟩,⟨⟨Z671,Z4512,Z671,Z671⟩,⟨(R u10 Z1321 10),Z5587,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2265 108),(R Z7057 u94 94),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z809,(R Z4754 u8 8),Z809,Z809⟩,⟨Z1508,Z5874,Z1508,Z1508⟩,⟨(R u64 Z2449 64),(R Z7426 u104 104),(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3991 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1018,Z5081,Z1018,Z1018⟩,⟨(R Z1788 u163 163),Z6362,(R Z1788 u163 163),(R Z1788 u163 163)⟩,⟨(R u116 Z2697 116),(R Z7805 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R (R u10 (R Z481 u2 2) 10) u138 138),Z4292,(R (R u10 (R Z481 u2 2) 10) u138 138),(R (R u10 (R Z481 u2 2) 10) u138 138)⟩,⟨Z1194,(R Z5309 u56 56),Z1194,Z1194⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R Z6622 u104 104),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,(R u116 Z2892 116)⟩,⟨⟨(R u10 (R u6 Z689 6) 10),(R Z4576 u56 56),(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨(R u91 Z1380 91),(R Z5689 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z7112,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R u121 Z3138 121)⟩,⟨⟨Z825,(R Z4804 u8 8),Z825,Z825⟩,⟨(R Z1525 u158 158),(R Z5985 u94 94),(R Z1525 u158 158),(R Z1525 u158 158)⟩,⟨Z2547,(R Z7501 u94 94),Z2547,Z2547⟩,Z3540⟩⟩,⟨⟨⟨Z184,Z4052,Z184,Z184⟩,⟨(R u85 Z1070 85),Z5112,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z1846 108),Z6456,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u91 Z558 91),Z4368,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1233,Z5417,Z1233,Z1233⟩,⟨(R Z2138 u44 44),(R Z6782 u94 94),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u47 Z737 47),Z4644,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u27 Z1397 27),Z5742,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2366,Z7170,Z2366,Z2366⟩,Z3178⟩,⟨⟨Z887,(R (R Z4845 u8 8) u56 56),Z887,Z887⟩,⟨(R u91 Z1591 91),Z6110,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2577,Z7533,Z2577,Z2577⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,Z4906,Z934,Z934⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6252 u94 94),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2624 116),(R Z7661 u104 104),(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R Z349 u69 69),Z4156,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1134,Z5146,Z1134,Z1134⟩,⟨(R u101 Z1895 101),(R Z6525 u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2802⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4464,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1254,Z5506,Z1254,Z1254⟩,⟨(R u108 Z2253 108),(R Z6836 u94 94),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z2975 121)⟩,⟨⟨Z784,Z4724,Z784,Z784⟩,⟨Z1470,Z5845,Z1470,Z1470⟩,⟨(R u47 Z2401 47),Z7360,(R u47 Z2401 47),(R u47 Z2401 47)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,(R Z5038 u56 56),Z989,Z989⟩,⟨(R (R (R Z1735 u2 2) u38 38) u162 162),(R Z6317 u104 104),(R (R (R Z1735 u2 2) u38 38) u162 162),(R (R (R Z1735 u2 2) u38 38) u162 162)⟩,⟨(R u116 Z2684 116),(R Z7720 u94 94),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u1 Z417 1),Z4232,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1178 85),(R Z5189 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1970 37),Z6590,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2840⟩,⟨⟨(R u10 (R u6 Z676 6) 10),Z4528,(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨(R (R Z1354 u74 74) u94 94),Z5602,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨(R u108 Z2269 108),(R Z7074 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z813,(R Z4761 u8 8),Z813,Z813⟩,⟨Z1512,(R Z5923 u104 104),Z1512,Z1512⟩,⟨(R u108 Z2474 108),(R Z7438 u94 94),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3436⟩⟩,⟨⟨⟨Z149,(R Z4004 u8 8),Z149,Z149⟩,⟨(R u116 Z1025 116),Z5087,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1813,(R Z6369 u104 104),Z1813,Z1813⟩,(R u37 Z2703 37)⟩,⟨⟨(R u27 Z518 27),Z4312,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1203,(R Z5369 u56 56),Z1203,Z1203⟩,⟨(R Z2086 u169 169),Z6702,(R Z2086 u169 169),(R Z2086 u169 169)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z4592,(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u91 Z1384 91),Z5705,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),(R (R Z7120 u94 94) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z829,(R Z4811 u8 8),Z829,Z829⟩,⟨(R u27 Z1559 27),Z5994,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2560,Z7509,Z2560,Z2560⟩,Z3569⟩⟩,⟨⟨⟨Z189,Z4072,Z189,Z189⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5116,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z1853 108),(R Z6463 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2758⟩,⟨⟨(R u10 Z576 10),Z4388,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1238,Z5442,Z1238,Z1238⟩,⟨(R u108 Z2154 108),Z6787,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z745,(R Z4660 u56 56),Z745,Z745⟩,⟨(R u27 Z1401 27),Z5750,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2370,Z7297,Z2370,Z2370⟩,(R Z3205 u128 128)⟩,⟨⟨Z898,(R Z4853 u8 8),Z898,Z898⟩,⟨(R u91 Z1598 91),(R Z6125 u94 94),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2581 116),(R Z7544 u104 104),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),(R Z4917 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6261 u104 104),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2633,Z7676,Z2633,Z2633⟩⟩,⟨⟨Z385,Z4168,Z385,Z385⟩,⟨Z1155,Z5155,Z1155,Z1155⟩,⟨(R u101 Z1901 101),(R Z6538 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2806⟩,⟨⟨Z654,Z4480,Z654,Z654⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5538 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2257 108),Z6850,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z4735 u8 8),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R Z1496 u94 94),Z5850,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R u47 Z2408 47) u175 175),(R Z7375 u104 104),(R (R u47 Z2408 47) u175 175),(R (R u47 Z2408 47) u175 175)⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z113,Z3875,Z113,Z113⟩,⟨Z1000,Z5056,Z1000,Z1000⟩,⟨Z1760,Z6325,Z1760,Z1760⟩,⟨(R u116 Z2688 116),(R Z7742 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u10 Z462 10),Z4252,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1183,Z5209,Z1183,Z1183⟩,⟨(R u37 Z1974 37),(R Z6606 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2853⟩,⟨⟨(R u6 Z680 6),Z4544,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u27 Z1362 27),Z5610,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2273 108),(R Z7084 u94 94),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z817,(R Z4769 u8 8),Z817,Z817⟩,⟨Z1516,Z5965,Z1516,Z1516⟩,⟨(R u57 Z2497 57),Z7451,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3508⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),(R Z4024 u8 8),(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨Z1029,Z5092,Z1029,Z1029⟩,⟨Z1818,Z6377,Z1818,Z1818⟩,(R u37 Z2714 37)⟩,⟨⟨(R u27 Z531 27),Z4328,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1223 u56 56) u152 152),(R Z5399 u56 56),(R (R Z1223 u56 56) u152 152),(R (R Z1223 u56 56) u152 152)⟩,⟨(R u121 Z2106 121),(R Z6740 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2930 121)⟩,⟨⟨Z724,(R Z4608 u56 56),Z724,Z724⟩,⟨(R u91 Z1389 91),Z5716,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,(R Z7129 u104 104),Z2341,Z2341⟩,(R u64 Z3160 64)⟩,⟨⟨(R Z852 u21 21),(R Z4826 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1570 27),(R Z5999 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2564 u52 52),(R (R Z7514 u94 94) u104 104),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3575⟩⟩,⟨⟨⟨Z193,Z4096,Z193,Z193⟩,⟨Z1106,Z5125,Z1106,Z1106⟩,⟨(R u116 Z1860 116),(R Z6493 u94 94),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R (R Z2777 u38 38) u56 56) u182 182)⟩,⟨⟨Z596,Z4404,Z596,Z596⟩,⟨Z1242,Z5455,Z1242,Z1242⟩,⟨(R Z2168 u74 74),Z6796,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z2946⟩,⟨⟨Z755,Z4676,Z755,Z755⟩,⟨(R u91 Z1421 91),Z5767,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2376,Z7304,Z2376,Z2376⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R (R Z4864 u8 8) u56 56),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R u64 Z1616 64),(R Z6137 u104 104),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2585,(R Z7637 u94 94),Z2585,Z2585⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z964 91),Z4955,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6301,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2675 116),(R Z7694 u94 94),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4187,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1167,(R Z5168 u56 56),Z1167,Z1167⟩,⟨(R u101 Z1939 101),Z6558,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R Z2827 u56 56) u183 183)⟩,⟨⟨(R Z666 u69 69),Z4496,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5570,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2261 108),(R Z6860 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z2998⟩,⟨⟨Z805,(R Z4745 u8 8),Z805,Z805⟩,⟨Z1504,(R Z5869 u56 56),Z1504,Z1504⟩,⟨(R u47 Z2439 47),(R Z7403 u104 104),(R u47 Z2439 47),(R u47 Z2439 47)⟩,(R (R u64 (R Z3288 u56 56) 64) u192 192)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3979 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1011 u52 52),Z5066,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1765,Z6342,Z1765,Z1765⟩,⟨(R u116 Z2693 116),(R Z7770 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u10 Z472 10),Z4276,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1188 85),Z5221,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2009 u104 104) u111 111),(R Z6618 u104 104),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,Z2857⟩,⟨⟨(R u6 Z685 6),Z4560,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u27 Z1369 27),Z5651,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u47 (R u37 Z2278 37) 47),(R Z7107 u94 94),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,(R u57 Z3112 57)⟩,⟨⟨Z821,(R Z4784 u8 8),Z821,Z821⟩,⟨Z1520,Z5973,Z1520,Z1520⟩,⟨(R u121 Z2523 121),Z7459,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3515⟩⟩,⟨⟨⟨Z173,(R (R Z4036 u8 8) u56 56),Z173,Z173⟩,⟨(R u116 Z1033 116),Z5101,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1831,(R Z6449 u94 94),Z1831,Z1831⟩,(R u101 Z2734 101)⟩,⟨⟨(R u91 Z548 91),Z4348,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1229,(R Z5412 u56 56),Z1229,Z1229⟩,⟨(R u10 Z2126 10),Z6769,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u121 Z2934 121)⟩,⟨⟨Z729,Z4624,Z729,Z729⟩,⟨(R u91 Z1393 91),(R Z5734 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2354 u38 38) u174 174),Z7143,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,(R u64 Z3171 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4833 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1584 91),Z6018,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2570 116),(R Z7523 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3589⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),Z4116,(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨Z1110,Z5136,Z1110,Z1110⟩,⟨(R u37 Z1883 37),(R Z6497 u94 94),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2788⟩,⟨⟨(R u108 Z609 108),Z4424,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1246,Z5463,Z1246,Z1246⟩,⟨(R Z2194 u44 44),(R Z6818 u94 94),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z772 u111 111),Z4692,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u91 Z1425 91),(R Z5785 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2380,(R Z7335 u104 104),Z2380,Z2380⟩,(R u64 (R u47 Z3221 47) 64)⟩,⟨⟨Z920,(R Z4882 u8 8),Z920,Z920⟩,⟨(R u64 Z1622 64),Z6145,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2594,(R Z7644 u104 104),Z2594,Z2594⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34870 ok34870)
