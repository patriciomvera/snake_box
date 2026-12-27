import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s28546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964250382376) (lf 57349) (lf 57349)) (node (lf 129753983254668) (lf 1117024664016584800) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376104027) (lf 999880487445594132) (lf 6376104027) (lf 6376104027)) (lf 2040055)) (node (node (lf 117110136316053) (lf 116561655914580) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466519) (lf 1062947929088426016) (lf 1466519) (lf 1466519)) (node (lf 6510321745) (lf 8117360116132747804708) (lf 6510321745) (lf 6510321745)) (lf 70926889590881)) (node (node (lf 14966595743) (lf 1080956280014962716) (lf 14966595743) (lf 14966595743)) (node (lf 17114341567) (lf 135805256138832) (lf 17114341567) (lf 17114341567)) (node (lf 1621353597059760168) (lf 8707908134668730171440) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3473717)) (node (node (lf 1368103) (lf 8412679162496524402732) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 1152998479011282956) (lf 14832738445) (lf 14832738445)) (lf 140203907735727) (lf 3309933))) (node (node (node (lf 4630683653) (lf 963877534184423468) (lf 4630683653) (lf 4630683653)) (node (lf 3288719401) (lf 806241099718197260) (lf 3288719401) (lf 3288719401)) (node (lf 12839492374438441861148) (lf 8707601881097975398432) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8523833403)) (node (node (lf 14429708439) (lf 1008923977362178134) (lf 14429708439) (lf 14429708439)) (node (lf 8120639513) (lf 1112510065246175268) (lf 8120639513) (lf 8120639513)) (node (lf 6913040483) (lf 8781541981979301953572) (lf 6913040483) (lf 6913040483)) (lf 141304224751809)) (node (node (lf 4362346521) (lf 9298113862040845713436) (lf 4362346521) (lf 4362346521)) (node (lf 106115288670369) (lf 6051198665889813790732) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835670185) (lf 140746078945348) (lf 136904835670185) (lf 136904835670185)) (lf 3293509)) (node (node (lf 10920940896786848227364) (lf 9298167918430513791028) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5839167571) (lf 8781641047976964751372) (lf 5839167571) (lf 5839167571)) (lf 132507057856689) (lf 3252619))) (node (node (node (lf 13892968607) (lf 878307492533633076) (lf 13892968607) (lf 13892968607)) (node (lf 864788446912544936) (lf 1062947927746248716) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332690034719) (lf 1044923081460056096) (lf 53332690034719) (lf 53332690034719)) (lf 141304224768237)) (node (node (lf 14698143891) (lf 1135032463510175844) (lf 14698143891) (lf 14698143891)) (node (lf 4362559517) (lf 1112510066051481648) (lf 4362559517) (lf 4362559517)) (node (lf 130307766132963) (lf 8781695104366632828964) (lf 130307766132963) (lf 130307766132963)) (lf 3178765)) (node (node (lf 1008911880453079196) (lf 8412580081105698816040) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1459221260487139394) (lf 8117288045344570212364) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639378441399517284) (lf 8707863110767084290118) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342673)) (node (node (lf 1342130966965370924) (lf 1144046259633373248) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 134705007206549) (lf 720657309608706068) (lf 134705007206549) (lf 134705007206549)) (lf 2023635) (lf 878300893584719896))) (node (node (node (lf 1237139) (lf 1035935129162006586) (lf 1237139) (lf 1237139)) (node (lf 101716973625493) (lf 806241101060374560) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699579551) (lf 8191345248612301635616) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634616894)) (node (node (lf 6241361933) (lf 7084360455804573614104) (lf 6241361933) (lf 6241361933)) (node (lf 8389042205) (lf 135804584968260) (lf 8389042205) (lf 8389042205)) (node (lf 131407277777123) (lf 9445624775231123537968) (lf 131407277777123) (lf 131407277777123)) (lf 3309861)) (node (node (lf 88255274414894044026257412) (lf 9150593959243499175976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 876623) (lf 792710504794947596) (lf 876623) (lf 876623)) (node (lf 139104127393965) (lf 8707863122861712195676) (lf 139104127393965) (lf 139104127393965)) (lf 3514795)) (node (node (lf 59926672416805) (lf 9150548947436481200212) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798001593970114710) (lf 792714902841458708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980582645) (lf 131954482839580)))) (node (node (node (node (lf 286727) (lf 1026927928699289640) (lf 286727) (lf 286727)) (node (lf 11142328850567662002214) (lf 1117024664285020260) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14967087323) (lf 1153002877057892372) (lf 14967087323) (lf 14967087323)) (lf 2039929)) (node (node (lf 954862087250813074) (lf 126457260564582) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1368215) (lf 1153009474127421472) (lf 1368215) (lf 1368215)) (node (lf 53332555735073) (lf 8781442902787499622436) (lf 53332555735073) (lf 53332555735073)) (lf 14167680482238421270592)) (node (node (lf 1302679) (lf 7822194192156302082076) (lf 1302679) (lf 1302679)) (node (lf 12819226783) (lf 140749501890640) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404873) (lf 9445795912016963928112) (lf 132506789404873) (lf 132506789404873)) (lf 3473719)) (node (node (lf 11745435815) (lf 7896071250339426730030) (lf 11745435815) (lf 11745435815)) (node (lf 5436465223) (lf 8707754992490189996044) (lf 5436465223) (lf 5436465223)) (lf 9372026984762366017710) (lf 3244399))) (node (node (node (lf 13490266265) (lf 131954482970668) (lf 13490266265) (lf 13490266265)) (node (lf 4362477609) (lf 76973800456204) (lf 4362477609) (lf 4362477609)) (node (lf 123709890928797) (lf 7305703374689027883040) (lf 123709890928797) (lf 123709890928797)) (lf 16980598971)) (node (node (lf 88520954929301) (lf 1135024766928781398) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622837) (lf 1112518861339328548) (lf 16711622837) (lf 16711622837)) (node (lf 8634112179769926238370) (lf 1062939679261327396) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141303956250849)) (node (node (lf 88521357631641) (lf 1080987066340999196) (lf 88521357631641) (lf 88521357631641)) (node (lf 869299194036617376) (lf 666609716033650700) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7449976939) (lf 1071978764487606340) (lf 7449976939) (lf 7449976939)) (lf 3227975)) (node (node (lf 15637749927) (lf 9298167921729048674362) (lf 15637749927) (lf 15637749927)) (node (lf 14698602707) (lf 8781650055176219508748) (lf 14698602707) (lf 14698602707)) (lf 1085498367919587504) (lf 3449251))) (node (node (node (lf 13825851550) (lf 1008913530995081268) (lf 13825851550) (lf 13825851550)) (node (lf 1080969475564880040) (lf 806232304161914900) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 69825364451415) (lf 891800692518862880) (lf 69825364451415) (lf 69825364451415)) (lf 141304224719069)) (node (node (lf 119859250954386) (lf 1144040762276560998) (lf 119859250954386) (lf 119859250954386)) (node (lf 8389091381) (lf 1112518862144634928) (lf 8389091381) (lf 8389091381)) (node (lf 130307766132901) (lf 96762392510512) (lf 130307766132901) (lf 130307766132901)) (lf 3293453)) (node (node (lf 303139) (lf 1035937876733116456) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 8781370831999322030092) (lf 1630279) (lf 1630279)) (node (lf 1639378441399468076) (lf 1044956066809086032) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3277145)) (node (node (lf 3288703013) (lf 1035945575461994582) (lf 3288703013) (lf 3288703013)) (node (lf 1098999269653364884) (lf 8707583860102396117012) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056371) (lf 963877532842246168))) (node (node (node (lf 83417800140907063963435012) (lf 1144021520219095098) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319124) (lf 891811143248035872) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9371950412022486253726) (lf 8560289137286418513952) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099734106334)) (node (node (lf 10537312397) (lf 9298023787849274884120) (lf 10537312397) (lf 10537312397)) (node (lf 11658900736126092673052) (lf 130853897093188) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 131407143526599) (lf 1062946276331094064) (lf 131407143526599) (lf 131407143526599)) (lf 3424553)) (node (node (lf 99517413499043) (lf 7084360466799689891884) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695949) (lf 8191147079233580695564) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 8707908159957497610334) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359079)) (node (node (lf 3020201997) (lf 9371954912317672259668) (lf 3020201997) (lf 3020201997)) (node (lf 8120967255) (lf 8191147083631627206676) (lf 8120967255) (lf 8120967255)) (lf 16980549861) (lf 878294296917508126)))) (node (node (node (node (lf 1335443) (lf 1135014319756378152) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 1144052859924365436) (lf 16040468655) (lf 16040468655)) (node (lf 1827035) (lf 8781713109969049321492) (lf 1827035) (lf 1827035)) (lf 1153058410315284712)) (node (node (lf 2080579607) (lf 139651400097918) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 806241101328810020) (lf 1515577) (lf 1515577)) (node (lf 70925010214945) (lf 999889283538518052) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002305)) (node (node (lf 14966841503) (lf 7084360458003596869660) (lf 14966841503) (lf 14966841503)) (node (lf 4362477601) (lf 1112519964609069148) (lf 4362477601) (lf 4362477601)) (node (lf 132506789388489) (lf 1062958370958917700) (lf 132506789388489) (lf 132506789388489)) (lf 3350935)) (node (node (lf 15503581351) (lf 7084387492795500675124) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 999876089399083020) (lf 7449731143) (lf 7449731143)) (lf 9372022478413690945710) (lf 3342703))) (node (node (node (lf 13423149208) (lf 878307492130979886) (lf 13423149208) (lf 13423149208)) (node (lf 132503030849709) (lf 98415686582284) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265136760400524181660) (lf 8560081971703559094304) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9372081034554964132026)) (node (node (lf 101715631349909) (lf 131956428505155) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416524441) (lf 96761587064880) (lf 12416524441) (lf 12416524441)) (node (lf 59930430971973) (lf 8560280132286187012132) (lf 59930430971973) (lf 59930430971973)) (lf 9482770506747171700960)) (node (node (lf 123705863954585) (lf 900814494077648926) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933327044768) (lf 8707529812508821061644) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040960235) (lf 1071986461069115460) (lf 16040960235) (lf 16040960235)) (lf 3260747)) (node (node (lf 15637749925) (lf 9298113881832055013440) (lf 15637749925) (lf 15637749925)) (node (lf 1744981) (lf 9445777877827245113356) (lf 1744981) (lf 1744981)) (lf 111830139851395718072385586) (lf 3219847))) (node (node (node (lf 5436219405) (lf 1135014320561684532) (lf 5436219405) (lf 5436219405)) (node (lf 417827) (lf 98416223453204) (lf 417827) (lf 417827)) (node (lf 105785658228184424664186958) (lf 8781541979780278698016) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1153060609606975724)) (node (node (lf 2214830101) (lf 1135043458626453624) (lf 2214830101) (lf 2214830101)) (node (lf 4362510381) (lf 108863664209988) (lf 4362510381) (lf 4362510381)) (node (lf 1099005867797004452) (lf 1062946276330995760) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3227925)) (node (node (lf 1017911383462019235) (lf 8412670153098246389800) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127008023060679) (lf 7305649320498383061004) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091621) (lf 1044957166320730192) (lf 139104396091621) (lf 139104396091621)) (lf 3244381)) (node (node (lf 368677) (lf 131956697792612) (lf 368677) (lf 368677)) (node (lf 6376054855) (lf 738671707312914452) (lf 6376054855) (lf 6376054855)) (lf 9224480056518695862450) (lf 1135014318682636312))) (node (node (node (lf 83418980840616371454885892) (lf 1008911876090257472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123072213014) (lf 87968916832288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329693) (lf 8707908125872637149216) (lf 70925010329693) (lf 70925010329693)) (lf 9408965512754617893054)) (node (node (lf 121506840682645) (lf 8265105198911463276568) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341791) (lf 135802974240838) (lf 4228341791) (lf 4228341791)) (node (lf 9076843046387410583718) (lf 8560280138883256778800) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195179)) (node (node (lf 125905692598437) (lf 7896071249239915102252) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695939) (lf 9445525676248111906828) (lf 1695939) (lf 1695939)) (lf 69826438324327) (lf 3539303)) (node (node (lf 97318390243469) (lf 9150593984532266614870) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510256153) (lf 9445525680646158417940) (lf 6510256153) (lf 6510256153)) (lf 16443547829) (lf 1035935127282958366)))) (node (node (node (node (lf 1409392645) (lf 878304193461829676) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 806232303625043980) (lf 1450033) (lf 1450033)) (node (lf 53332555817045) (lf 738678305187987488) (lf 53332555817045) (lf 53332555817045)) (lf 1153058410315186360)) (node (node (lf 10671562903) (lf 131955624009812) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 891811143516471332) (lf 4362543145) (lf 4362543145)) (node (lf 123709958095008) (lf 891802891542118436) (lf 123709958095008) (lf 123709958095008)) (lf 141304358904033)) (node (node (lf 4362346527) (lf 8265006121918684200988) (lf 4362346527) (lf 4362346527)) (node (lf 96718788228421268019740704) (lf 1071986465699643500) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 128108474212521) (lf 122052099571780) (lf 128108474212521) (lf 128108474212521)) (lf 3178821)) (node (node (lf 89464347826477860678582308) (lf 8265096207105371308084) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 16040845519) (lf 1152998479011381260) (lf 16040845519) (lf 16040845519)) (lf 141303419363561) (lf 3424627))) (node (node (node (lf 1206988891270258692) (lf 131954482987054) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106114751766697) (lf 999897532962947084) (lf 106114751766697) (lf 106114751766697)) (node (lf 9298167940976408625308) (lf 891800691847757856) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8658067565)) (node (node (lf 10671595667) (lf 1144037463741677664) (lf 10671595667) (lf 10671595667)) (node (lf 16845889723) (lf 1112497971423395888) (lf 16845889723) (lf 16845889723)) (node (lf 59930162274341) (lf 8707863092075386617892) (lf 59930162274341) (lf 59930162274341)) (lf 9482761497348356702400)) (node (node (lf 123708011454621) (lf 1080990365010149406) (lf 123708011454621) (lf 123708011454621)) (node (lf 581699) (lf 6493974566855176880140) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 1062958370958999622) (lf 16846282987) (lf 16846282987)) (lf 3211601)) (node (node (lf 15637881001) (lf 9298167925027583557696) (lf 15637881001) (lf 15637881001)) (node (lf 5704818709) (lf 6051252713483388846100) (lf 5704818709) (lf 5704818709)) (lf 2007251) (lf 3441023))) (node (node (node (lf 5570207763) (lf 954870335869190202) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 1112518860265586708) (lf 1466515) (lf 1466515)) (node (lf 140202833862871) (lf 1044923081460154400) (lf 140202833862871) (lf 140202833862871)) (lf 1153060609204256988)) (node (node (lf 6241394717) (lf 7822122132363240767512) (lf 6241394717) (lf 6241394717)) (node (lf 8389140525) (lf 7986610244) (lf 8389140525) (lf 8389140525)) (node (lf 61029942616135) (lf 8117459201921619902512) (lf 61029942616135) (lf 61029942616135)) (lf 3277089)) (node (node (lf 55528894308389) (lf 1080981569588084776) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 8560027917512914272268) (lf 15638012103) (lf 15638012103)) (node (lf 132507057627309) (lf 1062977062656868432) (lf 132507057627309) (lf 132507057627309)) (lf 3211615)) (node (node (lf 892973) (lf 136355549610104) (lf 892973) (lf 892973)) (node (lf 1108007568553951430) (lf 8560027921910960783380) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121131061) (lf 878304192388087836))) (node (node (node (lf 117108257235091) (lf 131954483134528) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515671) (lf 1112510064977739808) (lf 1515671) (lf 1515671)) (node (lf 6510338081) (lf 9445804910420125663264) (lf 6510338081) (lf 6510338081)) (lf 70927023841345)) (node (node (lf 1302559) (lf 9150593950447406153752) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 135804450734160) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755045) (lf 8560289146082511536176) (lf 66527500755045) (lf 66527500755045)) (lf 3326251)) (node (node (lf 1026915284316102818) (lf 131954818514988) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1925315) (lf 999876089398984716) (lf 1925315) (lf 1925315)) (lf 13503584176538449985582) (lf 3178861)) (node (node (lf 96768634421388) (lf 1117024663345496150) (lf 96768634421388) (lf 96768634421388)) (node (lf 1549291054145634328) (lf 1153002877057794068) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 991351) (lf 878297596123529256))))) (node (node (node (node (node (lf 155653) (lf 954870334661230632) (lf 155653) (lf 155653)) (node (lf 1062946280693858444) (lf 1135039062526099552) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376087635) (lf 1044916484390387732) (lf 6376087635) (lf 6376087635)) (lf 2089207)) (node (node (lf 117110136348821) (lf 117661167542358) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564839) (lf 1112518861070893088) (lf 1564839) (lf 1564839)) (node (lf 8657838173) (lf 8191147092427720228900) (lf 8657838173) (lf 8657838173)) (lf 70926889590849)) (node (node (lf 10805829783) (lf 6641602571436743295004) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 129754385449040) (lf 12819325103) (lf 12819325103)) (node (lf 136904835916005) (lf 8781695110963702595632) (lf 136904835916005) (lf 136904835916005)) (lf 3359031)) (node (node (lf 3154452519) (lf 9150611975841031946284) (lf 3154452519) (lf 3154452519)) (node (lf 15906480269) (lf 891789697402585100) (lf 15906480269) (lf 15906480269)) (lf 131407411994799) (lf 3342701))) (node (node (node (lf 4630814725) (lf 1008913530458210348) (lf 4630814725) (lf 4630814725)) (node (lf 4362477615) (lf 1112485874379390988) (lf 4362477615) (lf 4362477615)) (node (lf 12839492372788973043740) (lf 8781388857392947822624) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114833147)) (node (node (lf 963857191877664914) (lf 1035945575126450262) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953526453) (lf 1044933530847346724) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 990882084149657636) (lf 15504023779) (lf 15504023779)) (lf 141304224686305)) (node (node (lf 6509830169) (lf 8265105201110486532124) (lf 6509830169) (lf 6509830169)) (node (lf 141300197695665) (lf 6493920523659648335884) (lf 141300197695665) (lf 141300197695665)) (node (lf 9150666052579048063144) (lf 1062970465587003460) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661)) (node (node (lf 11342766245) (lf 1080989266974900276) (lf 11342766245) (lf 11342766245)) (node (lf 6107603027) (lf 9445723834631716569100) (lf 6107603027) (lf 6107603027)) (lf 141303419347121) (lf 3375481))) (node (node (node (lf 1425566) (lf 109964250480692) (lf 1425566) (lf 1425566)) (node (lf 8855301943827497320616) (lf 1112518859728715788) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 69825498701911) (lf 1062937480237973536) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768221)) (node (node (lf 102265185861778) (lf 131956831969382) (lf 102265185861778) (lf 102265185861778)) (node (lf 8389140539) (lf 999897535378866224) (lf 8389140539) (lf 8389140539)) (node (lf 128108474425509) (lf 9445777891021384646692) (lf 128108474425509) (lf 128108474425509)) (lf 3195149)) (node (node (lf 1008911880453079192) (lf 8486367057400671240232) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1459212463387459588) (lf 8191075021639542636556) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639370194860933164) (lf 8781650087062056714310) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3178841)) (node (node (lf 1342130966965354530) (lf 1035944475950366804) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 134155184283858) (lf 8117288049742616723476) (lf 134155184283858) (lf 134155184283858)) (lf 2023603) (lf 878307490654584856))) (node (node (node (lf 1728659) (lf 131954483085370) (lf 1728659) (lf 1728659)) (node (lf 134702322458773) (lf 1112485875721568288) (lf 134702322458773) (lf 134702322458773)) (node (lf 9371954918371161194702) (lf 8707854082677108604960) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358985967)) (node (node (lf 10805813397) (lf 7896017195049270280216) (lf 10805813397) (lf 10805813397)) (node (lf 8388976669) (lf 135805256138820) (lf 8388976669) (lf 8388976669)) (node (lf 131407277777095) (lf 990888681219424304) (lf 131407277777095) (lf 131407277777095)) (lf 3326245)) (node (node (lf 95119098552483) (lf 1080989266169593896) (lf 95119098552483) (lf 95119098552483)) (node (lf 876611) (lf 7305703363693911605260) (lf 876611) (lf 876611)) (node (lf 9298240007368016167116) (lf 9445732885811436437596) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375461)) (node (node (lf 3288702989) (lf 8486511196778003169364) (lf 3288702989) (lf 3288702989)) (node (lf 6510272597) (lf 7305703368091958116372) (lf 6510272597) (lf 6510272597)) (lf 16712114405) (lf 1116999920441557020)))) (node (node (node (node (lf 548871) (lf 1035935127954047016) (lf 548871) (lf 548871)) (node (lf 11879702695) (lf 1144046262183510118) (lf 11879702695) (lf 11879702695)) (node (lf 14832853203) (lf 8707854076080038838292) (lf 14832853203) (lf 14832853203)) (lf 8658034793)) (node (node (lf 954862087519248530) (lf 16107765955) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2023591) (lf 1153009474127978528) (lf 2023591) (lf 2023591)) (node (lf 70925010313249) (lf 891802890871013412) (lf 70925010313249) (lf 70925010313249)) (lf 141304359002361)) (node (node (lf 1564831) (lf 7895981168451274506268) (lf 1564831) (lf 1564831)) (node (lf 17114325167) (lf 140754065293392) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404841) (lf 9445804919216218685488) (lf 132506789404841) (lf 132506789404841)) (lf 3277117)) (node (node (lf 15503532199) (lf 8265006131814288850990) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 8781541968785162420236) (lf 6376005711) (lf 6376005711)) (lf 8855513644349823500462) (lf 3260783))) (node (node (node (lf 1376408) (lf 1116999921515298860) (lf 1376408) (lf 1376408)) (node (lf 11215908654132681343016) (lf 135799081828364) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 139103322218653) (lf 792721500716531744) (lf 139103322218653) (lf 139103322218653)) (lf 17114816747)) (node (node (lf 10268893333) (lf 1144031966183538774) (lf 10268893333) (lf 10268893333)) (node (lf 12953526441) (lf 1071955128611618852) (lf 12953526441) (lf 12953526441)) (node (lf 1876069) (lf 1071946878650286116) (lf 1876069) (lf 1876069)) (lf 141303956250817)) (node (node (lf 106113677910173) (lf 1117024659453181980) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231119024) (lf 8117234002149041668108) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 893035) (lf 1153043558988234820) (lf 893035) (lf 893035)) (lf 3162443)) (node (node (lf 11879653541) (lf 1144046259230720058) (lf 11879653541) (lf 11879653541)) (node (lf 14430134419) (lf 9445732841830971326476) (lf 14430134419) (lf 14430134419)) (lf 1153054011731837104) (lf 3473785))) (node (node (node (lf 13825851550) (lf 1026927929504596020) (lf 13825851550) (lf 13825851550)) (node (lf 1080969475564863656) (lf 806241100255068180) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 52232909938719) (lf 8117459193125526880288) (lf 52232909938719) (lf 52232909938719)) (lf 141304224653533)) (node (node (lf 119859250970770) (lf 136355549569144) (lf 119859250970770) (lf 119859250970770)) (node (lf 3959791645) (lf 1112519961656279088) (lf 3959791645) (lf 3959791645)) (node (lf 134706081079461) (lf 990888681219326000) (lf 134706081079461) (lf 134706081079461)) (lf 3326221)) (node (node (lf 11208532131) (lf 1117002670025932840) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511682) (lf 9445453618654073847820) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507057873125) (lf 1062970465587003472) (lf 132507057873125) (lf 132507057873125)) (lf 3490139)) (node (node (lf 401453) (lf 131955758268502) (lf 401453) (lf 401453)) (node (lf 134155184283796) (lf 8781370836397368541204) (lf 134155184283796) (lf 134155184283796)) (lf 1859795) (lf 1008913529116033048))) (node (node (node (lf 83418980732527781374738436) (lf 109964250579008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 1112497970349654048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843297) (lf 8707863089876363362336) (lf 1843297) (lf 1843297)) (lf 9445881521099734106302)) (node (node (lf 14832345237) (lf 7896161310237346398232) (lf 14832345237) (lf 14832345237)) (node (lf 4362592315) (lf 135805658841156) (lf 4362592315) (lf 4362592315)) (node (lf 131407143297191) (lf 1071953475720052784) (lf 131407143297191) (lf 131407143297191)) (lf 3457321)) (node (node (lf 125905692565667) (lf 1080962878158569516) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679555) (lf 8560081960708442816524) (lf 1679555) (lf 1679555)) (node (lf 9298226494919463764140) (lf 8781713150650979549278) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408231)) (node (node (lf 7315234853) (lf 1135039061720793172) (lf 7315234853) (lf 7315234853)) (node (lf 6510272537) (lf 8560081965106489327636) (lf 6510272537) (lf 6510272537)) (lf 16980549845) (lf 878296495940796446)))) (node (node (node (node (lf 1597587) (lf 1144021519011135528) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 16576446515) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 6493992592248802672672) (lf 1794259) (lf 1794259)) (lf 9445854497302812360888)) (node (node (lf 5838675991) (lf 963886881576763476) (lf 5838675991) (lf 5838675991)) (node (lf 3825639465) (lf 1112485875990003748) (lf 3825639465) (lf 3825639465)) (node (lf 141302345490653) (lf 1044925280483311652) (lf 141302345490653) (lf 141302345490653)) (lf 141304358969585)) (node (node (lf 1318945) (lf 7822230220953321111580) (lf 1318945) (lf 1318945)) (node (lf 8657575985) (lf 1153057309192093790) (lf 8657575985) (lf 8657575985)) (node (lf 132506789388457) (lf 1071965570347876420) (lf 132506789388457) (lf 132506789388457)) (lf 3440961)) (node (node (lf 1035923583082487970) (lf 8264979113515059462196) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7449862223) (lf 1044912086343876620) (lf 7449862223) (lf 7449862223)) (lf 132507192107241) (lf 3482023))) (node (node (node (lf 13423149208) (lf 109964250431534) (lf 13423149208) (lf 13423149208)) (node (lf 106114751783081) (lf 135799081926668) (lf 106114751783081) (lf 106114751783081)) (node (lf 9298167940976811344028) (lf 8707655924293503942688) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2072701)) (node (node (lf 12416393365) (lf 131956429316192) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 98418102403120) (lf 16711622825) (lf 16711622825)) (node (lf 59930430971941) (lf 8707854084876131860516) (lf 59930430971941) (lf 59930430971941)) (lf 9482770506747171700928)) (node (node (lf 123708011454623) (lf 8264916051025648255006) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027619828400288) (lf 8781316788803793485836) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15906726115) (lf 1153051255569743940) (lf 15906726115) (lf 15906726115)) (lf 3293515)) (node (node (lf 12416589993) (lf 1080981571198697536) (lf 12416589993) (lf 12416589993)) (node (lf 5704933445) (lf 8781713105571002810380) (lf 5704933445) (lf 5704933445)) (lf 2023669) (lf 3416479))) (node (node (node (lf 5436219425) (lf 1144021519816441908) (lf 5436219425) (lf 5436219425)) (node (lf 1482931) (lf 135799618797588) (lf 1482931) (lf 1482931)) (node (lf 105784551419033653416149022) (lf 9445624766435030515744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1153060609606975708)) (node (node (lf 51129505521685) (lf 1144050657881211000) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362510365) (lf 135802974158916) (lf 4362510365) (lf 4362510365)) (node (lf 1099008066820260004) (lf 1071953475719954480) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277077)) (node (node (lf 1351717) (lf 9150539916047970631720) (lf 1351717) (lf 1351717)) (node (lf 963883583378350274) (lf 738667310071709708) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 132507057823949) (lf 1062971565098647632) (lf 132507057823949) (lf 132507057823949)) (lf 3277149)) (node (node (lf 3020201997) (lf 1117018065336205412) (lf 3020201997) (lf 3020201997)) (node (lf 52232641470535) (lf 738671708118220820) (lf 52232641470535) (lf 52232641470535)) (lf 8389599349) (lf 1144021517937393688))) (node (node (node (lf 83418980840616371656237060) (lf 1008913531800387648) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515699) (lf 135800424103968) (lf 1515699) (lf 1515699)) (node (lf 53332690051105) (lf 8781695102167609573408) (lf 53332690051105) (lf 53332690051105)) (lf 2105473)) (node (node (lf 121506840682637) (lf 1080981568514342936) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341883) (lf 1062958375723958342) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266164902) (lf 8707854091473201627184) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244331)) (node (node (lf 125906229469349) (lf 8265006130714777223212) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794255) (lf 891789696731480076) (lf 1794255) (lf 1794255)) (lf 69826438291503) (lf 3178857)) (node (node (lf 130304007577765) (lf 9371954913417183887446) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120868889) (lf 81369229721620) (lf 8120868889) (lf 8120868889)) (lf 16443416757) (lf 131954482855966)))) (node (node (node (node (lf 2483134469) (lf 878307491996762156) (lf 2483134469) (lf 2483134469)) (node (lf 26941189365801) (lf 1112477078286237708) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725718605909) (lf 8117306070738196004896) (lf 68725718605909) (lf 68725718605909)) (lf 2056315)) (node (node (lf 14429659287) (lf 1117009268907638868) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 98417297195044) (lf 8120705081) (lf 8120705081)) (node (lf 1153045214564941984) (lf 8117459195324550135844) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358904001)) (node (node (lf 6509830175) (lf 1080969474154692636) (lf 6509830175) (lf 6509830175)) (node (lf 106115691323553) (lf 1112519965682810988) (lf 106115691323553) (lf 106115691323553)) (node (lf 136905372803273) (lf 127550328799300) (lf 136905372803273) (lf 136905372803273)) (lf 3195205)) (node (node (lf 10920940892388331929636) (lf 8412670159695316156468) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1827023) (lf 8191345237617185357836) (lf 1827023) (lf 1827023)) (lf 132507192074417) (lf 3473779))) (node (node (node (lf 11544002701) (lf 1116999921649516590) (lf 11544002701) (lf 11544002701)) (node (lf 132503030833321) (lf 1112511163147206668) (lf 132503030833321) (lf 132503030833321)) (node (lf 1826911) (lf 87966299488288) (lf 1826911) (lf 1826911)) (lf 8658067549)) (node (node (lf 12550660253) (lf 1035953271707844708) (lf 12550660253) (lf 12550660253)) (node (lf 137451705688242) (lf 98418102501424) (lf 137451705688242) (lf 137451705688242)) (node (lf 64328208785445) (lf 8781650068370359042084) (lf 64328208785445) (lf 64328208785445)) (lf 3318163)) (node (node (lf 123708011454617) (lf 7895990182247599030312) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630403) (lf 720652910756888588) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 1071965570347958342) (lf 1941613) (lf 1941613)) (lf 3244369)) (node (node (lf 8560118009301034123428) (lf 1080989267780206656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7852433429) (lf 6493974571253223391252) (lf 7852433429) (lf 7852433429)) (lf 2007219) (lf 3211649))) (node (node (node (lf 10134659219) (lf 963877535123947578) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1153057304226037780) (lf 1482805) (lf 1482805)) (node (lf 123710025162911) (lf 1062937480238071840) (lf 123710025162911) (lf 123710025162911)) (lf 2089087)) (node (node (lf 1946329101) (lf 1080949682676662296) (lf 1946329101) (lf 1946329101)) (node (lf 8389140509) (lf 16576544836) (lf 8389140509) (lf 8389140509)) (node (lf 61029808365639) (lf 8191246178216592326704) (lf 61029808365639) (lf 61029808365639)) (lf 3178789)) (node (node (lf 55528894341157) (lf 9150548923247225389096) (lf 55528894341157) (lf 55528894341157)) (node (lf 15570903238) (lf 8707601870102859120652) (lf 15570903238) (lf 15570903238)) (node (lf 139104127590605) (lf 1153049056546455632) (lf 139104127590605) (lf 139104127590605)) (lf 3277151)) (node (node (lf 7315234829) (lf 139654084493438) (lf 7315234829) (lf 7315234829)) (node (lf 1108007568553951382) (lf 8707601874500905631764) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389566565) (lf 878307490923020316))) (node (node (node (lf 99516339626131) (lf 1116999922857476160) (lf 99516339626131) (lf 99516339626131)) (node (lf 2023609) (lf 999887084515123232) (lf 2023609) (lf 2023609)) (node (lf 70925010329681) (lf 792723698934480932) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808609)) (node (node (lf 10805829783) (lf 1080990364607496216) (lf 10805829783) (lf 10805829783)) (node (lf 12953575611) (lf 122057803939920) (lf 12953575611) (lf 12953575611)) (node (lf 57731273498665) (lf 8707863098672456384560) (lf 57731273498665) (lf 57731273498665)) (lf 3440943)) (node (node (lf 1026919682362613922) (lf 8265096202707324796972) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1925339) (lf 1044912086343778316) (lf 1925339) (lf 1925339)) (lf 132507192090799) (lf 3195245)) (node (node (lf 129754184655012) (lf 1144046261109768278) (lf 129754184655012) (lf 129754184655012)) (node (lf 1549304248956272664) (lf 891794095449096212) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 1040503) (lf 878300894658461736))))) (node (node (node (node (node (lf 286725) (lf 963877533915988008) (lf 286725) (lf 286725)) (node (lf 1433647) (lf 1144046261780856928) (lf 1433647) (lf 1433647)) (node (lf 8255168603) (lf 1062930883168305172) (lf 8255168603) (lf 8255168603)) (lf 2023655)) (node (node (lf 810733705035423890) (lf 123158725681248) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1564823) (lf 1071955128343183392) (lf 1564823) (lf 1564823)) (node (lf 6510321697) (lf 8560081973902582349860) (lf 6510321697) (lf 6510321697)) (lf 70926889394241)) (node (node (lf 12819112095) (lf 6862963500321660567580) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 135805524607056) (lf 12819325087) (lf 12819325087)) (node (lf 128108608659625) (lf 9445777897618454413360) (lf 128108608659625) (lf 128108608659625)) (lf 3408183)) (node (node (lf 6912548903) (lf 1144046258291195948) (lf 6912548903) (lf 6912548903)) (node (lf 129757137707148) (lf 8117459182130410602508) (lf 129757137707148) (lf 129757137707148)) (lf 140203773452463) (lf 3162479))) (node (node (node (lf 4764917767) (lf 1026927928967725100) (lf 4764917767) (lf 4764917767)) (node (lf 3288703017) (lf 76970377764876) (lf 3288703017) (lf 3288703017)) (node (lf 12839492374438441811996) (lf 9445471644047699640352) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16980599019)) (node (node (lf 1253401) (lf 131955758227542) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 1112516662316040228) (lf 12416622761) (lf 12416622761)) (node (lf 15369789603) (lf 999889283538616356) (lf 15369789603) (lf 15369789603)) (lf 141304224686273)) (node (node (lf 6510092321) (lf 1080981568782778396) (lf 6510092321) (lf 6510092321)) (node (lf 141300197695649) (lf 666609715228344332) (lf 141300197695649) (lf 141300197695649)) (node (lf 9150666052578913616040) (lf 1071977664975962180) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162439)) (node (node (lf 128104447402149) (lf 1144046258828066868) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430150867) (lf 8560289126291302236172) (lf 14430150867) (lf 14430150867)) (lf 141303419314353) (lf 3408249))) (node (node (node (lf 1687710) (lf 954870335466537012) (lf 1687710) (lf 1687710)) (node (lf 1080961229026328744) (lf 1071955127001006092) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332690001951) (lf 1071944679626932256) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180253)) (node (node (lf 119857371906194) (lf 1117019164512288870) (lf 119857371906194) (lf 119857371906194)) (node (lf 3959857197) (lf 1112511165563125808) (lf 3959857197) (lf 3959857197)) (node (lf 130307497681061) (lf 8781713118765142343716) (lf 130307497681061) (lf 130307497681061)) (lf 3244301)) (node (node (lf 1008911880453062808) (lf 9150449844055423057960) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1459221259480481796) (lf 8560009903114404757516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441399517228) (lf 8781713137456840015942) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3211609)) (node (node (lf 1342130966965370914) (lf 131955624050772) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 120960574963860) (lf 8191075026037589147668) (lf 120960574963860) (lf 120960574963860)) (lf 2056419) (lf 109964250251288))) (node (node (node (lf 1220629) (lf 1116999922454822970) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 98417028661280) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8265145767599913156766) (lf 8781641058972081029152) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358887647)) (node (node (lf 10805813389) (lf 7084387477402337886232) (lf 10805813389) (lf 10805813389)) (node (lf 11658630516849915559964) (lf 129754385449028) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 131407277777063) (lf 999895880608383024) (lf 131407277777063) (lf 131407277777063)) (lf 3375401)) (node (node (lf 99517145063587) (lf 1117024660258488360) (lf 99517145063587) (lf 99517145063587)) (node (lf 876635) (lf 792710505600253964) (lf 876635) (lf 876635)) (node (lf 9298240007368016167084) (lf 8707908158857985982556) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391845)) (node (node (lf 7315267629) (lf 9150593983432754987092) (lf 7315267629) (lf 7315267629)) (node (lf 8120885333) (lf 792714903646765076) (lf 8120885333) (lf 8120885333)) (lf 16712114389) (lf 1135014318951071772)))) (node (node (node (node (lf 286739) (lf 131954482937896) (lf 286739) (lf 286739)) (node (lf 131403519221927) (lf 1135043461646352504) (lf 131403519221927) (lf 131403519221927)) (node (lf 16846135515) (lf 8707863083279293595668) (lf 16846135515) (lf 16846135515)) (lf 113643749955258445950943288)) (node (node (lf 954862087519273109) (lf 136352865214584) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 2023575) (lf 1153057305031344160) (lf 2023575) (lf 2023575)) (node (lf 8657838161) (lf 90165322743844) (lf 8657838161) (lf 8657838161)) (lf 141304359002353)) (node (node (lf 1826975) (lf 8264916049926136627228) (lf 1826975) (lf 1826975)) (node (lf 17114325151) (lf 1112518865097424988) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915977) (lf 108857020432452) (lf 136904835915977) (lf 136904835915977)) (lf 3309885)) (node (node (lf 11745419427) (lf 1080969475362652206) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 9445624755439914237964) (lf 7449747535) (lf 7449747535)) (lf 9372026984762365821102) (lf 3285391))) (node (node (node (lf 1638552) (lf 1135014320024813612) (lf 1638552) (lf 1638552)) (node (lf 97318524526761) (lf 891811141905858572) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103053717661) (lf 8117360113933724549152) (lf 139103053717661) (lf 139103053717661)) (lf 17114816699)) (node (node (lf 10805780631) (lf 1026943873429831776) (lf 10805780631) (lf 10805780631)) (node (lf 12953526425) (lf 1112519960850972708) (lf 12953526425) (lf 12953526425)) (node (lf 59930162520133) (lf 1153011673150914596) (lf 59930162520133) (lf 59930162520133)) (lf 141303956119745)) (node (node (lf 123705863954589) (lf 1135039057962696732) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119008) (lf 8191020978444014092300) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255299691) (lf 1062977062656868420) (lf 8255299691) (lf 8255299691)) (lf 3195211)) (node (node (lf 128104984289445) (lf 8265096213702441074752) (lf 128104984289445) (lf 128104984289445)) (node (lf 14698569875) (lf 8707908114877520871436) (lf 14698569875) (lf 14698569875)) (lf 1153054011731804336) (lf 3539321))) (node (node (node (lf 3288604685) (lf 131954483036212) (lf 3288604685) (lf 3288604685)) (node (lf 434227) (lf 98416223354900) (lf 434227) (lf 434227)) (node (lf 69825364451359) (lf 8191246169420499304480) (lf 69825364451359) (lf 69825364451359)) (lf 139104664527069)) (node (node (lf 1286173) (lf 138554572824700) (lf 1286173) (lf 1286173)) (node (lf 8389091373) (lf 1153019922709741616) (lf 8389091373) (lf 8389091373)) (node (lf 1099008067021611234) (lf 999895880608284720) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3440913)) (node (node (lf 15235063971) (lf 7896161319033439420456) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512300269574) (lf 6493992581253686394892) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091627) (lf 1071977664975962192) (lf 139104396091627) (lf 139104396091627)) (lf 3178845)) (node (node (lf 3288702989) (lf 131956429357152) (lf 3288702989) (lf 3288702989)) (node (lf 1761367) (lf 9445453623052120358932) (lf 1761367) (lf 1761367)) (lf 1859763) (lf 131954482806808))) (node (node (node (lf 83418980840616371656237074) (lf 954870336271843392) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1098977826827436180) (lf 87966299349024) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338141) (lf 8781650066171335786528) (lf 6510338141) (lf 6510338141)) (lf 9445881521099733975230)) (node (node (lf 14832345229) (lf 8265096191712208519192) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 140754065293380) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394310) (lf 1153018270220681264) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522857)) (node (node (lf 125906229436579) (lf 7084387488397454164012) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794253) (lf 8707655913298387664908) (lf 1794253) (lf 1794253)) (node (lf 9298240007367613317292) (lf 8781713156148537688168) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3424615)) (node (node (lf 59926403915789) (lf 8412724221582542372950) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120885273) (lf 8707655917696434176020) (lf 8120885273) (lf 8120885273)) (lf 16980549813) (lf 878307491057238046)))) (node (node (node (node (lf 1597603) (lf 878297596391964716) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 806225706555179020) (lf 16040583343) (lf 16040583343)) (node (lf 2056411) (lf 738678304382681120) (lf 2056411) (lf 2056411)) (lf 1153058410315284664)) (node (node (lf 5838725143) (lf 1008922877850550356) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 98417297096740) (lf 3825639449) (lf 3825639449)) (node (lf 141302345474209) (lf 1062939679261229092) (lf 141302345474209) (lf 141302345474209)) (lf 141304358969569)) (node (node (lf 18144022470681) (lf 7084387479601361141788) (lf 18144022470681) (lf 18144022470681)) (node (lf 8657575969) (lf 1062977067421630568) (lf 8657575969) (lf 8657575969)) (node (lf 136904835899593) (lf 1153030364848504900) (lf 136904835899593) (lf 136904835899593)) (lf 3522881)) (node (node (lf 1384489) (lf 8265006135112823734324) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 1062926485121794060) (lf 16040714439) (lf 16040714439)) (lf 141303419363565) (lf 3359091))) (node (node (node (lf 1155085) (lf 1008913530592428078) (lf 1155085) (lf 1155085)) (node (lf 132503030849705) (lf 990890333708189708) (lf 132503030849705) (lf 132503030849705)) (node (lf 9298167940976811278492) (lf 8781442900588476366880) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8389615725)) (node (node (lf 12416458905) (lf 1117015865977405536) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 96765009756208) (lf 16711622809) (lf 16711622809)) (node (lf 57731139018789) (lf 8781641061171104284708) (lf 57731139018789) (lf 57731139018789)) (lf 9482770506746634698944)) (node (node (lf 106113677893785) (lf 1080969474288910366) (lf 106113677893785) (lf 106113677893785)) (node (lf 1597507) (lf 9445399575458545303564) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 990900775847329862) (lf 16846266603) (lf 16846266603)) (lf 3342667)) (node (node (lf 128105521225897) (lf 9371909865326282195008) (lf 128105521225897) (lf 128105521225897)) (node (lf 6241820741) (lf 9445795892225754628108) (lf 6241820741) (lf 6241820741)) (lf 2056437) (lf 3359103))) (node (node (node (lf 149538950479904) (lf 878307492936286266) (lf 149538950479904) (lf 149538950479904)) (node (lf 1532083) (lf 990890334245060628) (lf 1532083) (lf 1532083)) (node (lf 105785658228184424664121374) (lf 990879885126402080) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1153060609606910172)) (node (node (lf 2214830093) (lf 1144052856904466556) (lf 2214830093) (lf 2214830093)) (node (lf 8389140533) (lf 5369266227) (lf 8389140533) (lf 8389140533)) (node (lf 1099008067021611172) (lf 1153018270220582960) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3293461)) (node (node (lf 29140078370853) (lf 8265105207707556298792) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177416278210) (lf 8117306059743079727116) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 132507057823917) (lf 1071978764487606352) (lf 132507057823917) (lf 132507057823917)) (lf 3293533)) (node (node (lf 7315234853) (lf 131956832010342) (lf 7315234853) (lf 7315234853)) (node (lf 122609976631495) (lf 8117306064141126238228) (lf 122609976631495) (lf 122609976631495)) (lf 8121131109) (lf 878294296783290396))) (node (node (node (lf 86321931657363) (lf 1026927930309902400) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564857) (lf 990879885126164512) (lf 1564857) (lf 1564857)) (node (lf 6510338129) (lf 9445777888822361391136) (lf 6510338129) (lf 6510338129)) (lf 70927023841401)) (node (node (lf 121506572181645) (lf 9150548914451132366872) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228243487) (lf 1153057307581481030) (lf 4228243487) (lf 4228243487)) (node (lf 9076870067985174806694) (lf 8781641067768174051376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260715)) (node (node (lf 125906229502117) (lf 1080969475228434476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925327) (lf 76971183210508) (lf 1925327) (lf 1925327)) (lf 13503584176538450182222) (lf 3228009)) (node (node (lf 130304007577741) (lf 1080989269256601686) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120967193) (lf 1062930883168206868) (lf 8120967193) (lf 8120967193)) (lf 9298276040562678857908) (lf 1135014319085289502)))) (node (node (node (node (lf 4630618117) (lf 109964250415148) (lf 4630618117) (lf 4630618117)) (node (lf 3288719405) (lf 806234502648332300) (lf 3288719405) (lf 3288719405)) (node (lf 12839492374438441861204) (lf 8191093047033168429088) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8523849851)) (node (node (lf 10671546515) (lf 1135023667417153620) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 135800692539428) (lf 3825541145) (lf 3825541145)) (node (lf 140752589668512) (lf 8560181053094384680996) (lf 140752589668512) (lf 140752589668512)) (lf 141304224751857)) (node (node (lf 2214830105) (lf 9298023790048298139676) (lf 2214830105) (lf 2214830105)) (node (lf 141300197744817) (lf 1153057310265835630) (lf 141300197744817) (lf 141300197744817)) (node (lf 136905372803241) (lf 129749620490308) (lf 136905372803241) (lf 136905372803241)) (lf 3227973)) (node (node (lf 10920940896786378440740) (lf 8265105214304626065460) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1958095) (lf 8560280119092047478796) (lf 1958095) (lf 1958095)) (lf 141303419363505) (lf 3506547))) (node (node (node (lf 13691486349) (lf 1135014320159031342) (lf 13691486349) (lf 13691486349)) (node (lf 132504104607917) (lf 1044933529236733964) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690034775) (lf 990879885126303776) (lf 53332690034775) (lf 53332690034775)) (lf 8389566573)) (node (node (lf 14698143901) (lf 131956697751652) (lf 14698143901) (lf 14698143901)) (node (lf 4362559541) (lf 135801497845808) (lf 4362559541) (lf 4362559541)) (node (lf 107598678076773038304280612) (lf 9445732855025110859812) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567)) (node (node (lf 864779649745649816) (lf 7822284270745919422504) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1728707) (lf 7305631306099873546252) (lf 1728707) (lf 1728707)) (node (lf 68726792478821) (lf 1153030364848586822) (lf 68726792478821) (lf 68726792478821)) (lf 3260753)) (node (node (lf 3959808045) (lf 1117024661869101120) (lf 3959808045) (lf 3959808045)) (node (lf 51132995510293) (lf 720657308803399700) (lf 51132995510293) (lf 51132995510293)) (lf 2056439) (lf 878294296514854936))) (node (node (node (lf 1220755) (lf 1008913531397734458) (lf 1220755) (lf 1220755)) (node (lf 3557072917) (lf 806234503990509600) (lf 3557072917) (lf 3557072917)) (node (lf 140202833862815) (lf 1071944679627030560) (lf 140202833862815) (lf 140202833862815)) (lf 70927023726687)) (node (node (lf 51129237020685) (lf 6641602569237720039448) (lf 51129237020685) (lf 51129237020685)) (node (lf 3557138461) (lf 135804450734148) (lf 3557138461) (lf 3557138461)) (node (lf 108203214782563847118798886) (lf 8707755012281399296048) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195173)) (node (node (lf 88253503491431971867082756) (lf 8412724196293774934056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 647235) (lf 8781388846397831544844) (lf 647235) (lf 647235)) (node (lf 139104127590573) (lf 1071986461069115472) (lf 139104127590573) (lf 139104127590573)) (lf 3293535)) (node (node (lf 3288703013) (lf 8265105231896812109908) (lf 3288703013) (lf 3288703013)) (node (lf 1108003719927611542) (lf 8781388850795878055956) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566549) (lf 963877533110681628))) (node (node (node (lf 99516339658901) (lf 1135014321366990912) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564851) (lf 1044933530578911264) (lf 1564851) (lf 1564851)) (node (lf 53332689952801) (lf 7305703376888051138596) (lf 53332689952801) (lf 53332689952801)) (lf 70927023808577)) (node (node (lf 1319071) (lf 6346391615862070296604) (lf 1319071) (lf 1319071)) (node (lf 12953575599) (lf 135804584968272) (lf 12953575599) (lf 12953575599)) (node (lf 66527500754985) (lf 8781650074967428808752) (lf 66527500754985) (lf 66527500754985)) (lf 3211569)) (node (node (lf 1026919682631049378) (lf 9298113870836938735660) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1053962173398220994) (lf 1062926485121695756) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 140203907735783) (lf 3244397)) (node (node (lf 1062946280693858444) (lf 1080989269927690336) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1549304248956256280) (lf 8707754996888236507156) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 974951) (lf 878304193193394216))))) (node (node (node (node (node (lf 155655) (lf 1008913530189774888) (lf 155655) (lf 155655)) (node (lf 7449485359) (lf 1080990369707769956) (lf 7449485359) (lf 7449485359)) (node (lf 12765696389844770185298) (lf 1071938082557263892) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 2023639)) (node (node (lf 954848893111279762) (lf 125357748936804) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 2023615) (lf 1112519960582537248) (lf 2023615) (lf 2023615)) (node (lf 70925010313297) (lf 8707655926492527198244) (lf 70925010313297) (lf 70925010313297)) (lf 70926620958785)) (node (node (lf 14966595743) (lf 7084324429206577840156) (lf 14966595743) (lf 14966595743)) (node (lf 17114325179) (lf 135805658841168) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803303) (lf 8781713125362212110384) (lf 136905372803303) (lf 136905372803303)) (lf 3424567)) (node (node (lf 6912598055) (lf 7822284274044454305838) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 8191246158425383026700) (lf 1695823) (lf 1695823)) (lf 9372026984762366017742) (lf 3211631))) (node (node (node (lf 4765048839) (lf 1035935128222482476) (lf 4765048839) (lf 4765048839)) (node (lf 4362477613) (lf 98415686483980) (lf 4362477613) (lf 4362477613)) (node (lf 139103322218709) (lf 792721499911225376) (lf 139103322218709) (lf 139103322218709)) (lf 16980599003)) (node (node (lf 2214797333) (lf 1117010368419266646) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 1062947929356861476) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 1044925280483409956) (lf 15504007331) (lf 15504007331)) (lf 141304224555201)) (node (node (lf 87046201075363972919820312) (lf 9371909845535072895004) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197630113) (lf 7305577262904345001996) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925227) (lf 1062971565098647620) (lf 1925227) (lf 1925227)) (lf 3211591)) (node (node (lf 11879653543) (lf 8265006138411358617658) (lf 11879653543) (lf 11879653543)) (node (lf 14698586323) (lf 8707863078881247084556) (lf 14698586323) (lf 14698586323)) (lf 1153054011731837160) (lf 3424633))) (node (node (node (lf 1687726) (lf 963877534721294388) (lf 1687726) (lf 1687726)) (node (lf 1080969475564880044) (lf 1112519959240359948) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825498701855) (lf 1153009474127560736) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719085)) (node (node (lf 119859250970780) (lf 1135033563021803622) (lf 119859250970780) (lf 119859250970780)) (node (lf 3959857181) (lf 1062947930162167856) (lf 3959857181) (lf 3959857181)) (node (lf 134706081112293) (lf 891809487940780080) (lf 134706081112293) (lf 134706081112293)) (lf 3260685)) (node (node (lf 1335331) (lf 1026930677478359080) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 8707583855704349605900) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788191944845590572) (lf 999920069864292432) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227993)) (node (node (lf 1417261) (lf 1008923977697722454) (lf 1417261) (lf 1417261)) (node (lf 134154714497172) (lf 8560009907512451268628) (lf 134154714497172) (lf 134154714497172)) (lf 2056403) (lf 954870333587488792))) (node (node (node (lf 46732801155093) (lf 1135014320964337722) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 135800424005664) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9371954918371161129118) (lf 9445723845626832846880) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358887615)) (node (node (lf 14832378013) (lf 7822284261949826400280) (lf 14832378013) (lf 14832378013)) (node (lf 11658900736126495326236) (lf 135805524607044) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 128108608413863) (lf 1044931877553176624) (lf 128108608413863) (lf 128108608413863)) (lf 3408169)) (node (node (lf 125905424130211) (lf 6862999537914772619308) (lf 125905424130211) (lf 125905424130211)) (node (lf 1486246157188972610) (lf 8117360102938608271372) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8855504637150434525356) (lf 8781713149551467921500) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3457381)) (node (node (lf 59926672416781) (lf 9298167936022699835476) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167513) (lf 8117360107336654782484) (lf 5839167513) (lf 5839167513)) (lf 16712114357) (lf 1144021518205829148)))) (node (node (node (node (lf 548883) (lf 1116999921246863400) (lf 548883) (lf 548883)) (node (lf 12819243183) (lf 1144050660901109880) (lf 12819243183) (lf 12819243183)) (node (lf 1810651) (lf 8707908119275567382548) (lf 1810651) (lf 1810651)) (lf 141303956185273)) (node (node (lf 1237015) (lf 138551888470140) (lf 1237015) (lf 1237015)) (node (lf 9076653869361316282518) (lf 792723697793630244) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510223393) (lf 990882084149559332) (lf 6510223393) (lf 6510223393)) (lf 141304359002337)) (node (node (lf 14966579351) (lf 6862999529118679597084) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 1071977669606621276) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 990900775847247940) (lf 136905372803301) (lf 136905372803301)) (lf 3326269)) (node (node (lf 15503515811) (lf 1144046258425413678) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 990868890010124300) (lf 6375989319) (lf 6375989319)) (lf 9372026984762097385646) (lf 3309935))) (node (node (node (lf 1638568) (lf 1144021519279570988) (lf 1638568) (lf 1638568)) (node (lf 106114751783085) (lf 1112497969007476748) (lf 106114751783085) (lf 106114751783085)) (node (lf 9298167940976811344076) (lf 8191147090228696973344) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16846250171)) (node (node (lf 10805780629) (lf 1035951072684589152) (lf 10805780629) (lf 10805780629)) (node (lf 16711688377) (lf 1153057305299779620) (lf 16711688377) (lf 16711688377)) (node (lf 59930162520101) (lf 8191345250811324891172) (lf 59930162520101) (lf 59930162520101)) (lf 141303419248833)) (node (node (lf 106113677910169) (lf 1144046257217454108) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231053472) (lf 8559955859918876213260) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 909419) (lf 1071984262045827140) (lf 909419) (lf 909419)) (lf 3244363)) (node (node (lf 12416524453) (lf 1080980471687053376) (lf 12416524453) (lf 12416524453)) (node (lf 8043744303020015894674) (lf 8781695091172493295628) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153054011597586608) (lf 3187075))) (node (node (node (lf 5436088333) (lf 1116999922052169780) (lf 5436088333) (lf 5436088333)) (node (lf 483379) (lf 135799618699284) (lf 483379) (lf 483379)) (node (lf 69825364418591) (lf 8707755003485306273824) (lf 69825364418591) (lf 69825364418591)) (lf 9445872513900345131228)) (node (node (lf 18143888187405) (lf 139654084452478) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389091357) (lf 1153057306105086000) (lf 8389091357) (lf 8389091357)) (node (lf 1062977070778040484) (lf 1044931877553078320) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3195157)) (node (node (lf 15235080355) (lf 8265096200508301541416) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 738667309266403340) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127639725) (lf 1153042459476590672) (lf 139104127639725) (lf 139104127639725)) (lf 3195229)) (node (node (lf 7315267629) (lf 1035953272043389028) (lf 7315267629) (lf 7315267629)) (node (lf 5839151175) (lf 6493992585651732906004) (lf 5839151175) (lf 5839151175)) (lf 1728691) (lf 1116999920173121560))) (node (node (node (lf 83418980840614172431630340) (lf 963877535526600768) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 466983) (lf 98417028759584) (lf 466983) (lf 466983)) (node (lf 53332690051153) (lf 9445732852826087604256) (lf 53332690051153) (lf 53332690051153)) (lf 9445881518900173848766)) (node (node (lf 88521223348365) (lf 9150539907251877609496) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341807) (lf 108863664291910) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394278) (lf 8191345257408394657840) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162411)) (node (node (lf 99517413531813) (lf 900825490133614636) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925325) (lf 8781442889593360089100) (lf 1925325) (lf 1925325)) (lf 1957999) (lf 3457383)) (node (node (lf 7315234829) (lf 1080987070233313366) (lf 7315234829) (lf 7315234829)) (node (lf 8120967253) (lf 8781442893991406600212) (lf 8120967253) (lf 8120967253)) (lf 16443547861) (lf 109964250300446)))) (node (node (node (node (lf 13020446866) (lf 878300894926897196) (lf 13020446866) (lf 13020446866)) (node (lf 1071961176731410598) (lf 1112470481216372748) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1810525) (lf 7305649331493499338784) (lf 1810525) (lf 1810525)) (lf 1121531563521933496)) (node (node (lf 10268893331) (lf 1026937276360065108) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 135800692441124) (lf 8120639541) (lf 8120639541)) (node (lf 140752589668572) (lf 1071946878650187812) (lf 140752589668572) (lf 140752589668572)) (lf 141304358969537)) (node (node (lf 2214846489) (lf 7822284264148849655836) (lf 2214846489) (lf 2214846489)) (node (lf 70922862469153) (lf 1112518865902731368) (lf 70922862469153) (lf 70922862469153)) (node (lf 136904835899561) (lf 120952453726276) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)) (node (node (lf 57727649128485) (lf 131954818580532) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695943) (lf 1071933684510752780) (lf 1695943) (lf 1695943)) (lf 132507192107185) (lf 3391859))) (node (node (node (lf 3020136461) (lf 1035935128356700206) (lf 3020136461) (lf 3020136461)) (node (lf 132504104607919) (lf 1112510063635562508) (lf 132504104607919) (lf 132504104607919)) (node (lf 9298154428528259072156) (lf 9445525687243228184608) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889492573)) (node (node (lf 828750302635278484) (lf 1135030264486920288) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 135801497747504) (lf 1531963) (lf 1531963)) (node (lf 64328745918533) (lf 8560289139485441769508) (lf 64328745918533) (lf 64328745918533)) (lf 9482770504547611443392)) (node (node (lf 123705863938201) (lf 131954818400286) (lf 123705863938201) (lf 123705863938201)) (node (lf 565315) (lf 6051252709085342334988) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 999907975236288582) (lf 16040943843) (lf 16040943843)) (lf 3178833)) (node (node (lf 15637815465) (lf 1080987068756918336) (lf 15637815465) (lf 15637815465)) (node (lf 6241820693) (lf 9445804899425009385484) (lf 6241820693) (lf 6241820693)) (lf 2007267) (lf 3383707))) (node (node (node (lf 1204243) (lf 109964250529850) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1062947928283119636) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424395685918) (lf 999887084515360800) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1139548161054703836)) (node (node (lf 51129505521677) (lf 7084252369413516525592) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362444829) (lf 12013142084) (lf 4362444829) (lf 4362444829)) (node (lf 1892455) (lf 891809488611885104) (lf 1892455) (lf 1892455)) (lf 3211553)) (node (node (lf 55528357437477) (lf 8412679160297501147176) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575865442498) (lf 8191093036038052151308) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091565) (lf 1153043558988234832) (lf 139104396091565) (lf 139104396091565)) (lf 3162463)) (node (node (lf 368653) (lf 1117019164847833190) (lf 368653) (lf 368653)) (node (lf 118211661586583) (lf 8191093040436098662420) (lf 118211661586583) (lf 118211661586583)) (lf 8121131093) (lf 878296495806578716))) (node (node (node (lf 99516071190675) (lf 1035935129564659776) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515687) (lf 990890335050367008) (lf 1515687) (lf 1515687)) (node (lf 8657838175) (lf 8781713116566119088160) (lf 8657838175) (lf 8657838175)) (lf 70927023841377)) (node (node (lf 990879889489035404) (lf 8412724187497681911832) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8523341871) (lf 120958292295760) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 9445723854422925869104) (lf 1908841) (lf 1908841)) (lf 3309867)) (node (node (lf 810742502202319010) (lf 1026930677746794540) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1794243) (lf 990868890010025996) (lf 1794243) (lf 1794243)) (lf 13503516619794991923246) (lf 3309929)) (node (node (lf 130303739076749) (lf 1080990368768245846) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549304248956272724) (lf 1071938082557165588) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 2023543) (lf 878296496611885096)))) (node (node (node (node (lf 2483200005) (lf 954870334929666092) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622121) (lf 1112479277309526028) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839366271999406669852) (lf 8560027928508030550048) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8523833435)) (node (node (lf 14429642899) (lf 1144030866671910996) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 990890335318802468) (lf 8120639529) (lf 8120639529)) (node (lf 140752589652128) (lf 8707755005684329529380) (lf 140752589652128) (lf 140752589652128)) (lf 141304224751841)) (node (node (lf 4362346525) (lf 1080980469271134236) (lf 4362346525) (lf 4362346525)) (node (lf 141300197744801) (lf 5903624713299868942348) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789159081) (lf 130849266335812) (lf 132506789159081) (lf 132506789159081)) (lf 3260741)) (node (node (lf 10920940896786848227366) (lf 1080981570393391156) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 184724396580942) (lf 8707854071681992327180) (lf 184724396580942) (lf 184724396580942)) (lf 141303419347177) (lf 3539315))) (node (node (node (lf 13691617421) (lf 878304193998700596) (lf 13691617421) (lf 13691617421)) (node (lf 132504104607913) (lf 1112516660705427468) (lf 132504104607913) (lf 132504104607913)) (node (lf 69825498701915) (lf 999887084515262496) (lf 69825498701915) (lf 69825498701915)) (lf 8389501021)) (node (node (lf 14698127507) (lf 1117018065000661092) (lf 14698127507) (lf 14698127507)) (node (lf 4362559533) (lf 990890336124108848) (lf 4362559533) (lf 4362559533)) (node (lf 107598678058756990325784612) (lf 8707908128071660404772) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3383707)) (node (node (lf 1008894837821505688) (lf 7896071247040891846696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1859779) (lf 720652911562194956) (lf 1859779) (lf 1859779)) (node (lf 68726792429613) (lf 8191345269503022563398) (lf 68726792429613) (lf 68726792429613)) (lf 3293521)) (node (node (lf 1342130966160048162) (lf 1135039060378615872) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 121510330785941) (lf 7305631310497920057364) (lf 121510330785941) (lf 121510330785941)) (lf 2023651) (lf 878296495538143256))) (node (node (node (lf 14161191059) (lf 1026927929907249210) (lf 14161191059) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 1112479278651703328) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610245099679) (lf 1153009474127659040) (lf 122610245099679) (lf 122610245099679)) (lf 115457138711704186634747966)) (node (node (lf 6241361941) (lf 8412490000317058220056) (lf 6241361941) (lf 6241361941)) (node (lf 8389042221) (lf 122057803939908) (lf 8389042221) (lf 8389042221)) (node (lf 108203214755541699262988326) (lf 8781541988576371720240) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227941)) (node (node (lf 88255274378863047984037892) (lf 1080987067146305576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 745551) (lf 9445471633052583362572) (lf 745551) (lf 745551)) (node (lf 130307497500845) (lf 1153052355081388112) (lf 130307497500845) (lf 130307497500845)) (lf 3318163)) (node (node (lf 26941055082509) (lf 1080981572540874836) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553853078) (lf 9445471637450629873684) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 7852433461) (lf 1008913529384468508))) (node (node (node (lf 117108525703317) (lf 1144021520621748288) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466535) (lf 1112516662047604768) (lf 1466535) (lf 1466535)) (node (lf 70925010329633) (lf 792723699739787300) (lf 70925010329633) (lf 70925010329633)) (lf 70927023611969)) (node (node (lf 12819112095) (lf 9371657643955939688476) (lf 12819112095) (lf 12819112095)) (node (lf 12953575583) (lf 127555362160720) (lf 12953575583) (lf 12953575583)) (node (lf 66527500738601) (lf 9445732861622180626480) (lf 66527500738601) (lf 66527500738601)) (lf 3375413)) (node (node (lf 1026919682631073957) (lf 8265105209906579554348) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15906611405) (lf 1071933684510654476) (lf 15906611405) (lf 15906611405)) (lf 132507192058031) (lf 3260781)) (node (node (lf 129754184654988) (lf 1080990369439334496) (lf 129754184654988) (lf 129754184654988)) (node (lf 1794139) (lf 990873288056635412) (lf 1794139) (lf 1794139)) (lf 974935) (lf 878307491728326696))))))
set_option maxRecDepth 524288 in
private def p28546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3e3d886ce9cdf0a141944e6d8312085a734c6b50d620abc19446d18f421b42470c8e105922392732c7af0e31394e05b8e3184ee085a69fce311ca634fc7348d41870203b401e4d3f9c620e1c1c58e6d1a7e39940298e6e9a7f34fc31f8d409cdf313c31f8c4a9cdb394c7198e5307020e2c1c68e310c660e1c0298c4f18a231340228639021e314c20484930cca10bc2318dfd8c0e37f2735c5390a6e1742734cd390c7e34d2733c0e70869394e7228e529ccb041c0224e539ca60144731c0531679397e130828e9a6f350c69d83931a6d350e1c6838b1a8525d62c081ff12e9393e332858c9c9b178432b4e3f8c520aea71bc33f0ba138c67188e3f070e38dc7288c4901a203647274e379c8a38da724c0e51c9938de1c380471c6e397c1888e3f1c92081407c83611a721514086877b1a6e1ec436b86fd0456065401580a51cc311e40934e5f9c7e312272dc2ad0651396623884209caf0aac1954e319c62391607e8e369c8336bc3bc4e319c820e1c71887790ef61ebc3d886ef0dfa01140238205061239647228e570726042472d8311009a03441158a2d145e2e2c59381950426397672a802a9cb703341028361167a038406d8c4b177e103c02e81c1056e032272cc387008e08147208e310f021d7c364877f0f1a1c2c3bd87b10dfa1de43d786ef04320d8472c8b3d06220ba411581ff04b606540df8147029205dc5a84e59840a0d8401c8005037d395e626804d170d3956059828e9c630d842a28e31009a2e22729cc49009a2e0a728c0fd0089393e69a80f517f5393601e836d0189392e057802c9c93079469c4e47821a38e2722c10d019a391459e80d1082236f45934e45819a035407080db189638e45df4e438f1a1c2a720c1e503c62e22365c7110d9538fe71b80fd1c6e0e2c029810d18991b663c686d88e9f1ec43a74e3d9b4e108271dc4090cca124c2334e3980ba362271bc387008938d620880c49c670e04079803c9c630d846278e2f83ca1512716c27f0b9a13ba35dc6bb068938ae12d817a8eab151470b87549c530c7c192828e9c4f0dac712c25904ae005a6c1cd830a89388e240848f18c138867108e2308ea12046b14e239c42353c2368d569c4311dc24684831a8d387e017802d056202da70ec103020a0a3a70dc18509b9386600c80391b06150a70bc75f0f01385604f83da9bab180c1838dd48cdb180c3364e138c521942708c25300fa0a9c13447358e6a0d9a707c71b0e71383636587110e8118563008614879718041e54e0b86020caa704c6010a361c1a30cc6010c31381e155802a9c0b1ec43bd4d978c02365a701c2b51b2d380628e8e008f6f0c0434d83308f6b1edc3da4e018c020acc3094dff82720cba38dc7b10e350f2e29083ca9bfb0e941ee4dfb8d961c443914df98eae1ebc39b450b8a1637de0c584f09beb180428b86129be717a42a8864e9be3180415985e10a3a184a6f7c30b0b1537662f48dd89bdb0aac180823f065537ae04084309bd3180c31186689bcf094c15185ed04d11bae3c986ea9bcb155c32a4de38e261e9e3d487a69bc317a4329426d84a609b26efc6230ca1377612982a304d1376e2ab81fe9bb3154432847158bda194a35ec6bd0e291dbe3c9876e9baf18042f18dd704ee184a3cac6010bce0aa430946bf8d7e1e542d84dd7894613c26eac62d0cd91ba638987a90dd11da63db87689ba717241474dd18c4617426e7c603061619b433785c9041a0a3a6e6c6230ca5372e12a86030c5a1742133c25304cd09ae129826a9b93074c0ea8b6c9b8f321c0ed8b4c9b8b076c29585449b87188c3354dc18296064a6dfc71f0da71e343694d89881e0312507c0c90cb3095415d85bd051d099612982648cab19642da8654941b181c04d83a507b5253630085e311dd24fe2f58656927b18044a644d58c0a063c25384ee899f251449f83e512790cce26785b709a90cbe1998275065d002e0058001080203841b380391b121caa4dec9bd141a19e45074dbd80ba03126ddc0ef00791dde03f803c86470c8c18e828e8d771c8428086bb0eed36e60fb8383007d36de3be8db58f421c726d9c283065503d61c080f500791c1e15786188df71c6c3d887448413082413886fb0f521c1a1aac33b06a9258630083cb856618621e2c3c50b720f2a4adc5b50b8e0f0a47cc1f1007d23d60c584f291df0acc30b48ed91da23bc47a83e311f1255604083c692a70ad430c494d856a185a478c8f112b625841f1895291e323c44aa83e5129d23c61f483ef129923b647588f107ca23b2475c3e907de23aa6d8c191094613ba6bdc045008e00bc01680a106120ac46bd4daf8f5e1bba6d6c4b10a8536ae151832c9b531b1c6d3c78d0ea5369619b84b900460d1237bc6bb0ded368e298837c9b4302bc0424d9f80460cdc1a281611b3b1c84370c75f0dc11bc63d886f09b3710441be4d998a5e081c0df4d978bc218526cac023032e12d40af4d93836e00ba6c8c2b10375363e3d987968e4b1ebc39247038a56150a37fc2710dfe1edc3814d8d835600ba6c5c6ef1b131ebc3604d87836200ba6c2c0ad051d360e3c0875f0d91360636286df8f421b7a6bfc4b30a8535f603a80169af718140c5828e9af30e740254d77855a04d405b4d75832213d24b2c4fb12c935ce0c584ee9ae3026c1ed44dd894213726b7c163002d) (q (ReplayFast.packedGroup 6 0x3c56053806a9e2714a42a144e3872a138a788c5311c8d3c3e0e980389e1b192c6cb4ee98bce3ba2785c3d11df13c261e884d913913c1e04285f3010d3c16083839b00893c0e1ce8f019c5a3bfe70e80449dfb1ea41ad4efb892a10d2475c39d11d53be61c884d906953bde6fd83449deb14d429985d09de70f441a64ef1881a174429a837c9dc70e742c9853109923b8a777c4ab06891d6639687589ddb14bc3964eeb8b960f6a759c3911d653ba615486149dcf00440bc4ee5879a0d32771c4c31dbd3b8620985d09dbf0dfc2b18afd8c9a19142068afd0ba13b7607e8e929db70c0c3b34ebf8a6207cc75f4ed981f23b5e1ce80449dab0e5c0234ed38aee1e1c3c486f10e523664004834e9da304a408281030f5e00aa767c37f0c96158a766c4b506893b2e1de83429d931ae435b86230ce13b1e183862d0ce13b1625184ee8ca71a2c3294ec386d20dd42b34ec18a623afe2cb85669d7b12ac2b34ebb8a62164c2b34eb99b0a00aa75bc401083d361605a8d849d4310047504eb5869a3ad41a14eb3896a3aca75ac7250e313ace1a284d90e321c941a74eb18b4213242b34eaf8bd6194a756c1f100753aae0d8802a9d530a3c753c09d002d3a962da83c7086d3a8e0a481be9d4311b420f4d9b8732366a74fc72506993a761b4803c9d371c243bc4e99840a010a74bc4010e6b06fc37c87349d2b080412544c3829a130a749c0e31b7939ee0db82489ce70ed41a14e3f8296005a70dc0dd003200e23d9c0e30f6538561de83469a8702b43d74d378f1e15da4b2c4d9069d25560d5802a92a7144412548eb8422011a106c7af041902c605480b1051d0836147820d0491130e26184e10951112e22587088f770e5c02547b380ba021a3d8c1c70495138e27183548f5f069c0d9828e8f530e5c02246bb866e1aea3d0c39d0f751e7e2fe8e1a8f3b07246e4479b8be625523ccc3f511d513762fe84dc89bf17f426f4343866e0d0a1a3c337068d0d0619b8340868b0cdc1a2460d8bf21832330c5fb0cc1197e2fd865e86970ce41a5434f86720d3a3c9c4f912c9097e126825e869b0ce41a6478d81c6254a3b3c2551c7d1d8638b8d368e670e6c73d47178712350a376c7170dd91c463d487328e1f1c4438746f98e221be2371c7110dc51cb63d8872c8dbb1ec436e44078ec2101a3b2c7930ecd0b9e3d982e68ebf1ecc3b2470d8ebe1c323a4c78d0e911dd63d087748e8f1e843a347298f421ca2384c7af0e111e163d787848eaf1ebc3ab45b18f3e16c23a5c79d0b611cce3cc85b08e631e6c2d844078e96101a1b3c73106cd1cbe39783668e5b1cb41b3472b8e660d9a384c72b06cd09c638482709c0718047014e098d5638226fbc6051bed142e302850a9beb0eac70a4dc38c06370a6ebc2b31be9140e2818dd69bdb1a6c6f647078c021c1a477c60111dd36c63028db091eb181447a435786760d5a334c6030cd119c630186708cd7180c33543af867a0eba30bc6010c2d184e30086128c231804308466f8c0619ba134c25304d113c630284f09aeb18146ba44f58c0a13d2276c60509d935ce3028d7289df181427744f38c0a13ca1a9c33b06a512a619f84a882a3095c0a84d718c0e35c21ecc60707b10f8630383e087b7181c1ed43df8c0e0f7a716c39d1ce5170e2e18e2c9be31a746f8494d8a2e25323c5c57908aa1e2c3adc78d0eb53a4613080849c8f0e541be440d881a391a747c0b5036600aa746c65d124d3a2e057802b1d0306cc0d38e1d1d0204f2744c20b1b813a1e105828e8f1f1d7c3c74e858a56076c70c4e838cba15e2740ce1d0466010a73fc0af005539f629485789cef0d1473acdb70a85363e31f84208e0b09c42d88d8f0e0939ce10980469cd70ca415182ad01093996184821303723936084828e9c8f102c2e84d379a6e0e3c1c88d549c8b0ab415180889c7706e41474d3f8d6a393435b46c38f621b0a57ec33d06f92bee0e38dac92eb21cc43f867b10f51d4e3a9878d0e3d254e07e8e38926b18fc2a246ef9cca1bba48ec275042d1eee33382150b191e5e30089528f03032c15dc25505750f7630383dc8edb1ea43b6411b9c8a046a3bfc2ad00551dee10281be8e1706bc344c0b300550b9e3cb85b0823734fc1c7838906c20d7c08d8e7d1a8e354c62b863f01b207942a2877f0f1a1d4c24284208237046c71d8e7d0939046e69f8e3b02360e0410c832f071e0e241b08e7d1aae354c62b8639062607942a2877f0f1a1c2c17380cd01a239dc600840f00ba10c406485eb1c250b9e1c78391071235541c382e7081e0adc57e8afb070203b448e87db019210c41be80630bd639aa08dce75071210243c0811b009a2e5208dc10d03ca0c4410c832f07220e241c383610092119c32d89750c7215143bd87b10f761a24739811b0b0224d24bac32f12ea357a3c0c36118b6317c59f81e50c7215143c0875f0d9239fc06680db1c8e2f0273fc039003a30ea73ec3871cf704340224e75871e0e2473a4e7387220e247394e3b9a8238ea73cc4ab0a8539de066840f086938ee71d8d3e9ce739cc5cb4e3b871e0e2471d8e759722013462b4e3b87220e241c38e751c762e5a73ac39107120e1c7398e3b821a38ea739c04d18b939c6242841e8efb026470f471d8ef61ec439c435d86c20d746d684b10ef21df43d787a10dde1c740df80050689) (ReplayFast.packedGroup 6 0x10a7fdc6f7038503ee03080fb01893fe615282649fef068c0a581769feb016c05580889fe7132c26285d08f17011402380f9040a1e2a7f8c12d0f513fbe1c6838b1a513e561b68f949f3f18fc2948bd89d770e347658e0f1f3d137e0c284a109bd07de264838303ee3aea7f6c0d908e610046c74feb8e3a150a7f4c01d06853f9e17e82169fcb02841ed4fe3899215927f0c0fd0f513f7e08387a89f0b10242498f8485df0bbc0e14fdd80220222723c33b1c8d1c1625087049fb70ab41964fd981360f724c8c20b041e36124b6c30505752416008817a85bb1174186866e80f301e400b42cb85ae0b741658990920724144b38903057a241a4b3c90505820b1c4b44905920a259c169896c9faf292c12e8a909c7b38f45b14209830e08227eac097002d3c6e2588f1a9fa712c41a24fcf9bf600e27e1c6c900711036260840c9f7f027c00b4f5383c607a46434f1b96b212e45d64e8d871611d41cf4e4980420d0a4f8c37b06da16542b149e18bb23d4a476c6050c06161a3ccc8ed0f3227841f583e713c927864f083f113e11e661f9879907da277271ec3d116d1373e294838d0e1110e6200838b0e5910ce219836d087132fe04c802c86cf00b401781891b21002e0058c1f1c92002c60f8ca71f7e3a340fa8cbf1b9e32c4244852b0c7e1ccc65b8fd30716100471e83669dfb0f441fc4e8d80163f0c60f4dcf9b9e329a740c0c91e3603126e7c00b183e013c6a08b589b071bdc0e04cc38d961e42005c00b194d2f666c180389247039c6c4400b9fa63f345ac8051190a23ac660852f1e0a32dc4918cb108020e340058bd91f7e0d9c552cda71f9d248e7e68b5900a232145528aa301ce248c7408033193b03f477e492381ce3f345ac8f05196e014464288eb19823efc5528aa3015a02d47438475072e32741ef83d1124604c424a80431986373c7464fd3866e324a7e8c38301c93f3e1db8ea09f9b03941b48e5081cb039401e400b9f9a002c60f4fcd9f9a32dc5528aa307363d8c022810f1e8639266428053194d002e005805d01fa39227e6c00b01ea32c4200846d194e0e2c00580f519623efc64983b51f97107c7e2cda70e7a0e7a005cb590016329a772c6c10071002e7e28aa5154601440278c85183e23ac0578f0501e23304768802b196e010c658838d0f5206cc0d38401041e327414783391dda016c29781d70e4e028c0058ee49f8b2a945518ca700a2013c6428e8b183d3f061a187538ea6107a7dfcfc1183e3efc0668fc516b203d47de8c93196232fc65383371e0a32dc7e4c46f071610041cf8fc79ece1ce27e2cfc1183e3efc0668aa51546329c0288e8b19093f067e08fc396b2013c6534fc19f7e03d406c8cb09f7f2f647df80d1183d3efe5ec8fbf01be32c27dfcfbf1c662d627dfc0db17b13ef61c1803c9f77383c1a14e9d9d3a011a7dcc0fd0085189e14c862683eb0e0c0fa4fb7873a011a7dac18509f606727d9c17702f2143c3ca4fb18cde19a413a856d8b6a18522b2c56506de15b27d7c411018d1ba600b8e25031a0a3a313c19f0dd20c62312c6250c4e0df27d6c5530a22133217bc2f70cbd3eae27c84dc9f53085408280489f4f081c0e0472b88021caa708c35909c5275e35b86b50bc223ba4e9c1390659273e346830b0b02370a4a5c5b50b7211641ed82850cd925262f68e10928f273c4a5894909f2251a4e7c9d309fe13f44e749d393ae13ec4e94fa58c4619b272cc4011cb13e8e204839906f93dae19c8f6a9f4311bc1cf4f9f890e0e7a7cec43108720ffc3198f9b8e121de42a247018dd61c027a5cf4b1b793e6608381429f2f199435b4f9586f6159a7c9c0e91b793e461b38da708393e3e07181011b793e3630085229f1706b40f9824a9f133a842008f469c57192c24a843506f6158a037ce2b00dd3e1e38487368dc71b8c3c14f6b92ca14a47b54f858c9610ba7c1c14902bd3e06394873a9eff124c21a4e77866e39da7bec5310b193dee3c3857682eb17c40ba4f799a6e1caa3acc75908a53dde1da8f549ea3008c7a84d9d9b3a057a79ec1cf1e790bbe17782089ddb0e447764f759d0e3dce08780449ee314ac0e78e9b0a853dbe01184b9068d3db629587089ed71ca43974f6981d200f20bac17504cd3d9e295872c9ecb011418480469ec70e6c7b0c11100893d7e29581cf037d3d7629581be9eb706c40bd4f559eaa0d0a6bdc3971af53d6600681be9eaf0ef47658f558ea63ada7a9c2970c193d467668d9d1b2939de2588e769e9f1bbc1a24dbf804236fa7a6c62d060e19aa7a5c30501913b2e0108eca9e931d5c22941f583ea00fa1fec4ff07f93d1e6d383668efb1df40164e71876a39c27a2c4b91e253d0e74387af0d113d0605083de9e7f0f4437dc3430df60fe271dc1a91c753cf62958dac9e770e4c3844f299e5225526bdc3531af60d5279cc05d002e052c147810b041e010a743c0451d0e011a79bc3af0ba13cd61ad8d8c9e670a9c1344dbf87723c546df83429e633bdc01c4f2f842608541474f2d877e3bd2795c10f02220a3a794c045008e02cc0558e8786123a1a793c0f900893ade2398eb69e4b03ac791c05d019118be1be80c90c5e0aea790c52f037d25961c889649c9b042c7264f1f80ba36f421b8f1d81923c6e08587669e330c1c31682ba9e230cec7884f1587723c5278bc0ab051d))) (q (q (ReplayFast.packedGroup 6 0x401a3a0c40f0e813c962078f24a1bb0ee45e950db8772301a86cc0d501b62f0286bc2ff048d43560bf8de70495434e129825702f9434619d87a91daa0df46d8845f06ad433e60c84b518b1433606a80e118a9432e6d48038a193328c7ab8ca4a18f328c7908d4ca18b0db41bd8568a18718143038356a18303f406341b583e6168426481ad1f1a05fc12981b4a17f038406d8bc28ea71d4c76550bd874a0f0a752c38d091a0e7a031c0fd0f1a103c0738d89018e018c85b82bb0ece3a9285dc0db077242e601c8dfb9bf60d0a85bc20f1fbf041402143219daa083c1058fdf072e41ec1ac835506a600cc3028d710b9e36120dacec3008e082c77f8321036a092a52ac3b50772295285acecb1bf6386a859c38d07123142858c481178531be237848718dd42be632846f18d942b625a90ab82923672854d07b1daa083c10587a9072e0cec7cf802b1c4a02cc7a190830c0a0d5a83dc1b3036e3b54107820b0f520e5c19d88eb1c4a420c1ab860509aa41ea853c35b005d429660d8c651e4305247904ef186fe3bc2839c36920e5428e1c6839e9e3b017478e8dbca14305fc84fc235008d3cee200852f1e7542760038068a13716847f14f7587363dd284cc09d013202126b1c47d0922358a84bc04502123a1a721c2051f710b9601c8e4305c942560d7802a9dc31054770500b86da0dec2b547419c7203ac80546f98df21d02849c497028142461cd804aa11f0174065508d86d20dd42b5508b85f61d9a844c5b50b8a1342843d08306ad421632e8a04a107181c050828ea1030da41ba8eb09f1b18147c6507f88f60e7a83ec7850e6d3a0e1c98e82a0f73a9c3d74fc38dee3f0a83cc39706b541de0db802aa0eb18043cc4e49877239227cfc0ab00550f5e04c80b6813f027c1eb4d9d80463672209c0e30825259e0f78f9e85970b2c4b34e2b86fe38aa395c38b0e553ace0118eb29e2b008478a452583e614927c5c5a11f15274e15189d2a05f008c7664eb183e63ac270ac0211c29163e17f858ea04f0bb481742f385e6409a26fc4fb09bd3ea61ce8fa88f3f13ec3cf4e759cea0d126fec69f1c0514de04d8dfc898714dc2614df58c0e37d26ebc5e31bad41ce1ba856884a3093c12881c38a5e070a838c33b06f9401e2078e469ff7383c1a24ebf8a5e3fea292c37f036e1684264817f1d7e05e40a5814d0aca192c292835909ea3ba429145258a4a00c2733c359005d15062078e668a4b380c292441b88361502229c40108a50f5e04d83d7200d37be1da8fe88f6702bc3d945059bde161a251c4a30a0a35ca71cc0eb1c713d160f08f44a0df0e34766906d9c1e0e7a7abc0d31ead350e0168d43005d41ae23c83d1071e114a834c72500120d32833cdb51fd1419605789549edf0ee47b750638612085a830c2b50c29417e0828e3aa0bb1c6c3c3505b89b21aea82cc3730089415e1da8ea0a0ab01dc00b4e5fa08a397a829c37d1c6f0cf471b50518bca1842827c74f1c0a107c1b28542a09b0ce4200838f0e1116262c58589061a14e4336c45d0cd93e3e2088f8e9b3b36741a2504b8196017407b5049874a0f62823c4011e75163e0978fda8b13163c1ba8588818701740615045867638fa779c38f1de5410e2f980811e6541062ea84ff207f0a7c306503d8ade197a81dc51d12c140e62f682669b2f1a841578d96a06f10ac24f503580fa02da819c42b0ca940c6185866ea05f19e4330c61d0cc140b60ff817ca0570c0c2c650298bc237326c0cd8102c1409e31086608c2f179c30b502585fe0cb2811c2a904d1185e1548616a0430aa42f382669c87390c363501f83b600e280ec5ed04d11cbe6da872ea0370cec19e8fd8a0330c24016802f197e1df40598189051d34ce144821695cb0ac4147410787961e5c01540f381e633445728ae71a3a041c0298c431a660e747168fa91b0a405e809835b0059405607e8ed6820f34cc0834d2783c62df2083cd1d01e616a468880f319a201440298b7d18863c1471990131a4e348c05280af08de2fd41db83d11d1a041c1fc5013805a147c015501182923662805c10b00ba18ba7d3c52f1f4d3e6607c83cd08a53e1e15382649a673b543d48309072e0cec0798ae515ce34cc1ac8d1d0b5238b42bf835701420a3c7c38f98a003014c6214f9981e633440298c43016a00aa7c3c0f319a22b9c0d7805318863c141ed8df50b963a4e0a880169a672b946bd40f381e6402c39d87470e7e1e3c39c8d3316fa3a4c68e900111d634c47c38d411a453e1e0158f9915ca2b9c29790111a223b541cb87a906b2081410780991a5a15dc7a18f8717e9404629783390872403e3998d2681e73474079848f18854036240839ea01734747cc900b1ffe310a805cd1d1f320e7c079cd3316fa2b94573846b01e626464c890099d3a04a40214fff891e0e7a7ccc38d071234c475c8d109f0f135c26c8d1106ae00ac1e680a5076e0fe2699cd1d1a66013c6214eb984223b52699d00115ca2b9c07e8043041e082c75c41459f0e0e7a083c7470e7503ce68e81071a4e11ec7ff8d331a460c9c0798144820f041c7cc839b046e0122749d001005d104e02e8e9308263624803cf070786021a802c5770f231be43c85003894613b2800d001188608d45728ae71ff9400668e823b046a013c5be804706d200fa7ffc46f1a393ff60d981a71c3a) (ReplayFast.packedGroup 6 0x7ec01f4117822e36d439d912f189e0e241cf913118d611bc6a08c62822f0cdc89a80451dae010c1c3839b0b52081408b8c71189e31dc63584d9214e23d40c48939042e14bc1858f79089a282a08bced70b52429c47a805319ba340468384d913aa24e4014811711f544d68978a8118e240bc61090a7034644ce0d78e4ca2632a041cd912aa25f44bc0298cdca25f44bc2d480531a02341c26c835b005e23d44ea512f873a014c563912b86b6437a88ac36b007d43ae12982570b761734266817a86bf0d7c875510d8156016c0434fff82921e746cc4965835e068c147435f822225945b18b3907120d7c5a68da51b6a1cec7ff4f979f6e3d16102911c86bf14ac7a2835f022225945b1838916720cdc75580a5091e44345b7839f0e721cdc378871b1c922c8c88a80451f2e0e6c5b45115840a0cdc08691149cf3052c73c8ff6a22b1c945b490471de62d9c0048f25056e0712886ca21073a084c022870b164600841dc86fb021a38f273cc17b038e39e27cbd0471c722d9a7a2c35f036204444b28b6307122ce45108eab008e010c04c839b16d238f423e839f0e721cdc38d87251c920d2c59184d7021602cc7a24965a22a25941af805322563e5c399910ca25b071c73a4f979f2e2d2439c86f11c0a06c48974f97840a28641c4839d04260854896839f08d63aac0228099051e443415a82ad091a2d2c2cc8f96a25b06c439c8e050de21c0c8968f5ea257014c1af81b11f6e2d2489587391c0a1bc4897c1cf0e063664896c4ab028e449a895d10d22530e6c023512783fe05e2892ce491665448e0048ef29cc7026414749658222398a1afc35f16d604445b183891672448c102912516de14a426c85770f0e1e2438d872912c94496510839d008a0d6c80c512396d6448c7db8b6ea247011c1cd8b6921d21ce439b871b0e4a25967e9800112c9446e055805b0145400e4e884d9200627527a2cdc1051d0d7e0298b4506be2bee1028f3c86bf2d1479e82071f6e2d22088c33b072e04447a280471c4a35ec1ac835f15f6321c6808c33004612d41a28db50e7643a43998cfa95f70e5c023833b1c4a35ec1ac835f00a630846388023096a0d146da873b1d1a1ccc635435f840a446c1af912118250d7e10291232242123c25891250e421c7c6da8e171b4e1cec1cf835f224e0d8457d5127807600fc06683811ce23202892ce4906822f3c1da80f51901448e1028c852243369488fc7210dee447629581d51d45446e029820522363cf62588f3ca23708148768c1e9e7b14ac0e78f3d000a39d27a2cf4521d544667268e389e8b04441cb911916722d346d2911b16d638441ac835509ae3d1288dcda51b6a1cec3908e17091e0e7c1b0879d1b594466088911580a6445288bce0f1b49445659b90ff9b4a12e4803d0ff0e411eee2948e748b071ce438d835d9c9236945904111872e044402280470f760d74619858321ce2fb22c1c48f072e008472483b9014e36d437d873b079a0434851835719f6341c2c18f57200e33ca1aec7bb072e01141ae90e786763894873435d872e011c102833b1c4a437c1ac873306ba30bc8888bba86bb0cdc24791131c9236d439d8e8d073e33e40ec835ca2272fa4746852b0e7210e46a08be68f771ccc3dd8397008a0cec7128337222603d40298c6b18c60e2c74684010e721cb42978c771c5a1c2a889c053179231ac888ce49221f383c74647bb8e661eea79ecf3d1c823d7a3ddc397008a0cec71290df06b21eec873c05d208a1c2a634c47d1c451eee02987bb0e4236d470b873b1d1a3cf463447bb9c922f145e38e8d0e3a3cf2088d0e716da2ce4088910f16d22dbc1c6848f073e1ce438d8e4916461cdc19b8dcf07fe1eea887d0e716da04445b7852916720cec712833721d21ce48878b2300ba411421c8b670e1638e2887cb3921d2441e39c91058e363922088d0e716722db47088b6b220a2c8c8838111067638943d48e2d021d441e59c8e1116d6441459184b10676389419b8b6921d214ac39c84390e362d9c1a083b11cbd44160108fd31b6a1cec8748b69021a1ea2874c38b08fa0e7a873d0e921cd1eee086805d01961eec82291038606085a087c10f220d14e60868e3908220e1415d85391b351c2e3858e4ca1c714bc87150e986763894882872121d20d646bd50e9a2063f4c0028f3d0ef236bc8748f5ea21b014c7468b42a20b4414885c35922130cec7128d7aa1e306bc87851078e160a3a088c111042a1eea72fc0eb1c72017404581090216397a882ce171e7a440e0298b44a2030e5c86150ff9c2e1c0a87ec1e512691c0e0e787029f5f3c540668faea1d72d1c0298b6c9e8b1c843c78f4516de0e3429490ea9e8b1c8470b805316923d1459b4f9b840e15e23c1c5291f351c3e3878782a1f700340384fed9e8e3fb287cc05d06d60db400b8f9321ef052c7264d89813201846c450ed83c214ac87650f5a09a1d347f650f39b9e1cda877cee702f2032c00a83030dd143b687790ec89cb13946e050f184c205da847c207039e423a877ce411d451d567f6863f0ea93ade06983bd1d6d1d6620084730eb1138e271839706aa139c831508f9e4239047a244118822423a876c4b903c2150a831c7a920c63b52875c57721d3081476a50e780a62d1a872c053166d438e1038576a1c302e400b50df808a406402350078702)) (q (ReplayFast.packedGroup 6 0x1a2410d8c5718922f0429581cf00420ee41a187210e321d7637b8725224606fa344c39d1eca38b476b80f5226223ec1b58e270eba3d7c71d86888ebb09e404e90b11d25086e3a18e110e663edc1028ed7073a1d744ea821b09320f1447b83df12c630045fd8bff08f20f441da89dc92c7392488f90c891ef0264050802b0a421e623aec0f903623aac04c80b7054e350447b87210eba39246008bfb17fe100483548f7839e14ac37b81bf028e45640bd47439f6e08143a18f3d18b11d0e7db82050e660d7c89880e903f600ea1afc35f1e7a35447ab8d411a91138e8768f3d194d0d7e79e8c028437437c2dd85cd1c4a44f454d411d822201d408e90ff16a5047603a8111023a2e5c10d82071e7a2e4c1ac84e28437044403a811d172e2cfc5c18391043606c41af8b9108f20f440e08b290a5228c419b81cf040e455c255805d224e051c0a5873508022e3c88c80eb0a7302cc748435f80ea044408e8b97043606c41cd81cf040e455c2559129224e052c7b0821684372e0c5cb8b9306b616a42589002823b01d4088839d023a38445c98afb008d047603a8a31167e044419b8b83023a2e441c7847907a207045948fb7040a084c385852b039e38e45c783b50802413439a8719000a0d0a0e0c0a7226d04760888075039e2cfc7db8205042a043408e8b290a72104471c8b8f03fe1d9c31f882c823b14ac01083b906861c8438f86f70da606fc0e0800d056e3eba08ac4d9096214a41a28e750d761c8410d8d36822301d45ca8c5b160604546bd83591ab2044465483330046065c25a87331aa611e46a08d4b09320ed47aa895d023a00a447b4111822a0e5c7b28ed50f52316c088810f042e39b413b802b21ce02da088cb031c5a044408bd1330055045662d8d39022e32a4011835f1aba0e443998d5308f20f446a08d4b076a10047aa83430df604547a4871886bf2c0c62d839d1dae38b408890df00560d6c0dc8e4c822f34e462d9155014a1ccc6a9847907a235043a18d4a82232c0c1ce8ed71c5a3d9404c828f016630140868d411aa63d5c6a540779aba32a469c83331ab216a40cb84b509b2281c47a896280eb04441af811700ea01dc6149149182645540528733185e11d474683d10e7644dc3a38bbb07f203d41da8c2ca293369401184b90e421bdc7cb8c350a52394e0f58e7480ef01d419b80771ca61ccc8a48c1d18463a342948d410e7210e460d51499b4a07846da85290e7645067468c6ca1e743cc1cf5113a292011a729c07700ea0e747db8ed71c5a3d941028e53014a0264889828f016604348768c17183a456c5dc5113a1da2972729c9d51dae0e747b291411c5a00ac016852103721ccc24c8e531ebe02748588151002e43e61b588faa163172c2db83c31ec7099c7fa4f5fa25e0a3a729c9d51dae0f1408483df0f3101de03a833722aa457485990b100ee2474102810f016e03d4699836906e200f401f8d7d038e051c2958f5e9a673d9410b80e904fe43e401e410f850a34ca03bc20507363d8c7b98e531cda01dc10b8ff704fe071c8ac810ea1633a74023804306d20dc41cd8099007e071c85890af81d202da7afcf5f0e6a1bdc378873f0f0e0e7c8578e23087e15e2858d0b3014a02cc6a080b92162005c0a38d9918a231b48579113179545768aa8fb71dae081404c9141036244c405b8d41054e073c8ab84ab02f6051c7af811b2161456e23a9112a2b312ac8ab45498e42385c2a451578a561c0c73a8779000a36bc7af50b18de61bdc6da873f1c9242c41cf51419f6e08141ce835b2282437a8aac02d22a73aac1ad514f897236728a5c2ff0651451625c84b1183d450679e8a7ca26b008c1e883b50df544c676b8e2d2261444e1e891369cf30ed444b4075a29e014c19b80750e66336c73c914b2226350489a87390e6e1c6c6d28c83190232242008dcea2273edc76b8099222603a402e80b3228139e666d91551cf20a141448099228939e666d91550362455c102891d016e03d489a87391c0a1bc473c8f6506d20dc401e803f22a635f273cc077042e14ac73c491d84ee24728abccdb1d3a03a4889c3372225455619b8ed71c5a44c4889cd41226a1ce438d8e492225450e25c87ba821f0e6c02380451ee63d8c7299143021d394e1cd80471ee63d8c7295153838e45460a38f5c80eb0d6c03a833306ce32147db85a913a101d601782b122a20da41b8803d007e35bc03a8097016d454601781a3008a44c43be514f80a600b41ad802d005614640d490131d56451c8a58e3b02123b5c8a2514d80c2005a8a5cf6522930da447d51479c4a2a4425c88bca28b085c021514380ee06340bd41e1804612e40f08e7480ef02cc03e8077228300f41b586e8a27f094c12b817aa27b134c25c888699b70e241c58cda990b12e42588c84a26b0e7c8748ff9891233ba74fc16f1ff1045e1af8111022e3a7c62783890e6631ac23a9135014a3aac610802313aa318c89dc3b520da0d0a89cc73b073d44d61e89137179203d46318743876a1bec1fc80010e861c947794e9f82220d7c08b873300a6337467d838908fa3a7c0d88c8700460f4489a811d014e2fb407a8f7719e544d689b91350df53a7e01580a507a244dc5f680f519e60ed41fc86fb0e86000474f513780420ee437d513597da0ed407a8cf2a2631c2c897c0e91c4e00f24eac38111f7) (ReplayFast.packedGroup 6 0x3f3408a4e2f840a44825cec149096a07446ce4b6da22e3a3257dcd8514ab38ec0154a2d86b6392a4bbc1b906b5248e6788cd909b233d23b9c7730a011dae0008f6a8e5b081c29784e782921cd21aac4b5039242aa082c39706aa1ea42738105020638ec6c280328e2f1cb43c34115822a00147828b6916da2884511901516de14a474687170e722d3438d8d511c922c8a38bcb6d004612e43ce8e748dbb18dc3b5441d876a120419b8e8d0e72107421c458387163e821aec0fd124504560028f050dba160c08a8f3d1dce0d7473f8e4b015e25dc38b89f5837206a449bce1d08251c5e5ce835b15f63b521aec35d221e27d208ac5830dba00147828f491ebe029405780ad126e0f1408a81b1005e0d641ef87171e06389451c8a55145a0f444494717866e1c5c4fa8e8d0e721c6c8928e490a5210e459549f59736257e596848120da3b2a2c1c6dd000a3c142c180f11cfe392c0578f5f12ee257c12c8253010925de303827b051616cc2df9101145e28ec50f81bb09a60f4425c851f13e9257e0028583015e3d7c7258e7f01e21b747828977037206a41ac8e1d008604f417e8e3b2236412488645838dba0014782895f0b060e74023820506ba36d439d8e8d21da2d5a2c1ce2f0b063a324bbcf1b0666080c0f2897706b63b5410291569dcf0d841c581e116ad257e0028f051ebe029408a81b1005e0d644af8a39142a456c516495f836200bc78280a5126e02b47a48897008a010c1b881ff12be36143748ff71dce17c4134495f86e60bf4185830312be04dc860495f82823e4c0bf85150a22257c35b8475091a2eaa7c9c37306d2410c4a4842e912f3d2470e81310252225c0ff8ff6912f410c13485ed086504560028f051ebe029449b86dd022a173c2dd85cd1c4a285451e83c7099a0ee4258889692bf257c11489b693b7171c33849cb914a22641f288ca926f44045178a1722b628ea08ac0051ebe02b47a486dd1e0a3c0c2d48f7f07be0d6c08a802f1396068c4b28e1d008624dc185844f13b53dfe19d83971daa1ea40828e1d0dd206447b0cdf506ad3d7e7a4915500560cec1cb91010346389477f4f49816a425279eca1d14723cf451a4ba5831206ea5cecb59173a2e9479ecda51e4711bc1c5906c970f0bf419541159e0a2e1c1c481149d2341a438c4e2f96ae423c5d441159e0a28ec5968b8714722e940108f03022a2ea236ec0051e0a2e9c7178b5b00461b745cf8e53876a443c1a14e318e763a3236ece2f16b6008c0028f05174e077471887390e6e1b7438d8725205e39241a18bad16620ec40788e7f1c9602bc046819506b2096c0ae9123171138c67828e8d174d38be0028f05174e29045218d511d1a441c5984d519cfe02bc0d181af22aa38743d44547868a36dc2a34d3780b6005a699c3b917f52be629483910e112b1629483910e59281e79d871893bb1abc197478383ca18fc3c1498b860219ba4b1c52912c52626203874a92c712e472941c187a2070249dc52b209924761e681c091f713ac1ab48f78c1e148a3b5c52b1c5d1d0e2048f7e8a7b14a42a2441b88360d0220ec3650e361d3c1a0853d08390d7e2558340823b03a4791407585ce1dac3cf4005800a01d45198b05157a047487f8a9c823b2c1408e8b07157a0a2c143827b051a085c1038f3d1d3a1d0c580411d957a2c142e085b304f60a341ce8fb7040a3cf458081b11d5602dc07a8af907860ed408e859911da3e341bc836f007a00fc0b58d7c823b2be45398abd160a16f42d9828704f62c2c198864f062e18dc4d84075800a01d408e8ac906be2b2c294828b050e085c531804706d20e6c01f8ac5038e1d546a08ac086bf2b240ec852b1dae298c0868d41158a1d54560411d823a0d7c0298a870a52078452f828b050e09ec14682171d3a081c79e8a7f0e8742bc755435f8b8216f42d9827b051a3edc1028053039e43b479e915714be29fc25581b11d563e3405b859901ea193c5468a79093e0f0c2468637076a279a08ec0531505044632b86b280eb001450d80531445001619b8075000a2d94674811119d614a408e8c7f1b4a1c6410d8ce51a82411c671421b9b4a1c8437b839b1e8a011a08ec11119d630ac3998ce50436043c08e874319cd0476615811119d61ccc672821b040a0e4c29483370962047467184011eae3de45f284d911f60e5c66b421b872614a419b8ed50086335c07c847907a207043ac8be501ea338a08ec38101ea00fc5f281c7004239d2088cfb7040a04448908c7e82231ccc6728c2b226235045f28f5719c5001603a8111023a086c1af89d522260814267852903c2073c65183370e6632941c98401208e1cd438c80051ce5133e87f8caa86bf0d7c10d88f7099d1dde3bb89dc91ef043c3a1ceab123a02dc4b18d32899f0d7c0d8802f06b23aac10d804700860e6c04c83df099e317462b8c4907a2081c49d822913120ab48a544cf808e0d7c7558043013206c4017835907360f7c74e837111ee3894188810b01320a3c15a8099051e02cc1568d41078a126426782211312261c1f1898a86bf086c3a1835f22260814271474398ba31641038f3c86bf1ccc10d8743040a0d7c47d896386e601047c948fb9eca38c469947439d3a011c02183710e8623de0a590e08e87011c1b88e25008644cc76a90a68d130cec1ad421b9f6e081439987431c22)))) (q (q (q (ReplayFast.packedGroup 6 0x353485a8c0699bb3b840654c858ece3c6435a4bed89562b268a8817a958f14ac2a3496781c2259a4c1c01d01c200e43628db51ce5260600e842f086a0ec406690b891bf0ed45e144cf8bf617f42ba406f81d6103c78f4005800a00d403784cf1302321c3ce84cf00de001467488df17da39240278c330e421bdc4c08c8701fa3944021839d040a3c8468348df899e01bc4c08c87000a00d43ce88df099e01bc4c08c87158e2b244c1839d1f5238b477f82791cfe06548568fae9307237c267806f1302321c6748d071c963c1467d847513060d646808a93a05e27d670790a29307133c03788df1cfe02bc7258ac7159227d41ad498191be01bc2678ce91e0a3d7c72f8cfb014a02b45f68475226e29441e88cdc91bf01bc2678ce91b060012267c06f000a133c46f898103b63bdc80a801d21762f3c8a18bee930300140ed8981202a260c548c7a9020629424c1c4cf00de3cf400288df130200747828a910e4636d4365873b0072036c4c14a918a560cdc7248fe913060ec41da873917ce38147b3854507fe3944073863306d210da4c1ce8d17d12606002806f099e237c0278bbb1c9236d439d8e8d126f1ccc61748df800a076c002806f099e35ec7b7801d006a3c1472580af1cfe24dc19d91010f523b541ac8e2503120ccc6428e1d068a0a9415987230d9600e406680851bea07f446f8981130524de002806f099e35ec7b78e7f032a02bc7258f05003a00d41ad8519202606e429081a9126e0e745488045097207f408188df13060f7c4c0c3ed130124de7828cdb126e322467e8cdf1b4a453c1e88e90926f02bc3dd914709722a4c49b4f6f9dee07b47b1c04f18253bde00e804f182612e46d287210dee1eec7cb8c349af700140ed8e5f099e0014027806f003a298477b8d7b06b230c47a2c52b1ced3bde0378005003a4554059852b1cee30c40d88ef70e4236d437b873b00de14ac2678005003a00d473a8e8d095630bc893839b028e444c0234ef780de29845318005003a00d41a28def095630b4893814b2231397e0578f5e899f01bc002801d099e31fc0f68e5f17ca3dbc39087230dee1b2c01c80cf185603f47a280429cbf133c0378c7f000a0cdc6d287210e321bdc7cb8ceb0a52397c6158f05208e339272fcc7f03da00746a8cda514a71c8c36580d50071133e0378005099e076c5f284e3803a42ea267c00503b600140378abd1576354461580d5003a42e40378abd15760ec41da8ce31cbe01bc1da8ce3157a2aec6a88c2b000a335c8aa80b301561ccc67283df07a201740759119029603543ee801683c300e42558ef680ef00246cc406f80de078400284cf09c6294c6ac90e11fc201da529c1e100de133c52990151ab9294e26781e100de294c6028005099e078403784e3195200d472487210dee3ffa529cb051606294a44bd11b074b0f642dc83a51ec5138e7828d53160a2c0c00e8f5f21fe354405280ad1aba301452883930772392469c87190e3e0f4439286d3069a001c06d806a899f01bc00281e1112e133c1ce8047040a3dfc0f3801d068a1c8439186f70d9600e427180db20d1138e44b8005003a0d1439086f700de0784267839d008e08140228f7f1f52413470884e2a09b39fc725810306b6447482644cf9efe079c00e83450e42385c78984ce9eff3d7c057901503ce00741a287210e46385c3658f130072036c6034897800a01bc0f08897097241ac0f3801d1efe43745e98fe90e461b2c803c0db00713dfe54e8a9b14a739fc05789f494a33d24782833b220238947bf4897896212ac00281e7003a29447f487230d9600e40378f5f015e078400280db01c2225a528c06f1ebe02bc25884ab03c20ee41da889798062ffc0d881e100de3d7c0578a5314a202b47a48005006a225c022804306e607fc877406f83c200140379067009a316c60c90071b49419e03781e1000a0134296cc5b09723062037c1e1000a448c296806f009a079c00e87bb18b901be03781e10a5a12c48478c590362448c62e84ab000a079c01a911f224e051c6cc90670de501be0f0908f17820ee40f0852d0962423c62c912318ba12ac00281e7036200747f487210e3e3aac37b86d3014a3664006814700dd448e0f08005003a0e7429681e7224601345378a73068a1c8c71680450d9600e438590d8a247001429681e7073a078401a84ab0962423c5378a7318b206c488b9127029644863858044a23f00141da8c5514e629bc01a912703fe052c0bf82612231445e00e8bc11c921c8c36590d9007114b60f0852ca22708147ae510f856e3c9287fcf491e05411e823878d19c536b62948daca1db039c20790c0a1cf037431b8bd8a1c32c145818f031e92073465490b182923d42847c04d000941b619f814d002d41ae25c84b1194d41a688e8bd2a09b2a6c54e8e3a8a5b00140268c5a880b14b42028708a00706442794faf958e38ec6804f6b871a3daa6dbc2a3051d2a465498a911e05367625a8d9c9b07013c61941e180a2001208aced50322418a002c0051f9a400c08a8005172a2d945cb852903c22d4c5198a31039e081c6c18b8f1f5e14a46db4d838f1a039c2078b292182392415b8d830e41400e80a80049f5f39246a88b289f43017c1e14db79b6e43f27c9c5810b0a148a7b5c5290aed3cf61c6838919bd3c6e2958e749dcf12ac2914115800a) (ReplayFast.packedGroup 6 0xdec21b44cf840a3a8a25bc63b084912b602e80e3010910ce2e083c282231684761405580aa044400e81db11d610cc84780d500721b146da8345096241ac0d58eef09c6300a219c04f03b600747a288eb03b60154088801d18e61eec8a281ab1dde0ece2718bc680f339ec122824b05fa0c8c7ed405580f201540db8111003a23ac4aa8e67014a0ecc86c81ef00721b2436086c51c2e1c946da8747068a0d0c25590db1a66383c1c8911709c630242d28733180211e41e8834b07f6135c52d43b3809e076c271811100f206dc02a8e6703b623ac1d98955003a2f2c4c18bc31d222f342d2843300721b0c39c8e8d0e662f12219c0cd0e6636245e283df016e0f4415682a7133e0b4c4d943b389c62efa03cc055036e00740ed8079076623ac4aa80b301aa00e436486c51c2e1bdc6da8345095644fc2198f7f1c1e12b47c68f2906e2017400b814702963d747268e98895b16944b38d4e886701540db801d03b60ecc06a80390d8a36d41a284ab227e0d0c1d884ad1f1a10ca256c05500f200740ed83b301aa00e43628db506860ec40db8345095644fc25686c91c2e1b0447585a5096e360c6af44b792aa02cc08883370a52383c57c854516160ffc3198f291eea0da424e8980895b42a457884339e520da403744079dd218542f1817a876701e40ed8055022225540598a6f14e63ca44c183710a5a3152128c3010b1901e602781db00aa06dc088801d11d625547cf80a50166151c03c8a87150a3ca47ba898306d231b485d8c6480f301540db8f9f0a8e076c00e87bb095644fc00e87bb095a12dc4b38529022223ac85490b312aa02cc19b8407073e3a34235863d04a20d0c39087190e46385c37b8dcf0d9614f41ff80390c660b3c4c0843303860dac0a3807884a304444aa80b3003a259c31e846b0a5223ac85490b3066e0ec41d9843300722f6436486c10c6a1e3c37b8dcf099e09444c44433866e0334219463d94f23dd4711443388663e741b68f1c880f00743dd84ad096e259c294811111d642a485983370e721cfc39b86c31c0a1bc438d8ac50f1e1c9401c853d06860e8c26782cf0c6a09440e1874b00123bcc2034547822223ac8548955016600745348a6b18a23a1c1b88967189614b602e8e3f2231015600e81db0a5a35440ed80550a8e138c5e94547809e14b602a88eb03b6044400e852d1b4a12e439187bb0d96401c5e5452d80aa076c08884e3177101560ed81b7003a3e7c01580b300aa013c06a80390d8a36d41a18da507622a7454d8e8713060da40378ca280ab00ac05990a911d6044429d801d066e08648698c5d183214b45378a7314e229b462485291b4a3dd41c8854700aa1c6462b86350c7a1b343928af907a2100c1a584db0e21434e01580b3014a3e7c4758111003a434c6d284b91b6a1eec39d8a87150a3dd48a050d3822242a400e8a5d14be305c7438f7513060da460e8c1b217711d41e886fb076201ba847cc5919d23172834ce491b6a1cec74690678e6630720f0c0cd03c13f3e06780389ddf42a48534e7b84a6095c0bb4dc1a17e3f3a6dbd0b518352f7e1298db6963b36d47774af5840a3c8252dc6090a45169e34f8ee887ef18e418a82e882233ee40888f5f03b623ac0888205003a419c82383450e421bdc7a285a6822342dc1fb81b71cfe0444023804306e207bc5898af51b0e3aac712812f1cf614246e08d8509c6296a589c3270b4a39ea57ac3f7036e07bc73f8f0517bd04460db90b711d63c1429d820b15ea2c4c6c38eab163a0c9c73a8ec9092a04440988d85008a0dc471241118b6616f430181109ceb180428a913f1b092c7657a8b131d560fdc10581db003a2c7465ec25904aa38941bb80fd01952c760db90b711d6361469d8b1d09561eea589c3f715ea076c0db8e7f1e0a14ec01a8bdf064e3a5257ac20b036e39fc19090b71e0a0fdc2d281db17be361c7558f490a220294056913f051e2c2c5898af522b6296a5efc01d0a5639d425c8cad197a44445ef48ef9d92275c47785b50ce1419e294801d1f2e39d2799cf331ca13ebe79d8ee581c23b92799c36900c53c6e3778f2093a313647b545a7a23a33021fbc3f70ce614ec79981db11d6169c78d835b1b1a0ccc82389d09e3723ac1fb801d0f52040c52890471e353cce1fb8f331ebf36347af835b015a2942799c3f70a5200740ed87bb1cee3eba72fc65d13d12b1e3c68c0687ef076c00e8f1b09560fdc72f8f5f1f7206b489f8ac71a7742dc7c68d85041639ec0978042958f42dc118820b02fe434c6c285b31e650fde47581db1e0a0c840db8e7f0ec22b1c83384b91b4a1c846da8e170e7641a46d28db50e761c7c3a487190eae12e400e85491cea41fc1b28d3b21b60f4423b83f70cea1142834cd55091a150a833ccab19762f74883907e958f3c143b0801d0f7612e4833906920fe2b1a834c65d0a521cfc3c78e430af1419e6528bd7209b441c7525047897212c46604fff8e3e1b4c0394faf8972002a211cda708453ea605280729f2f12e4258800a8a87150c1b0839e958f18e400e84e317a612e45634f7f9306353279ec5291e793dbe774817a8a9312e42a48da49e7b18e406d8bd89def0e241cf4e0d9c1a0e7a748cea50e723814707c6390a79371670680389b0718e46e24d7b819a00e2683c6010c061ada67dce251b0933a625887ba99bf)) (q (ReplayFast.packedGroup 6 0x4461d781d70222388a277cf9f1cb90ebe8548111075e083c10583b300aa0d6c0db8f9f005602cc277804f16062c1414744ef95022a0c14744a598423c8463b4079835614944b38e7b12aa083c10588eb06b644041cb87a901320a3c03c82a702fe36c42a9854b06ae237c86883a907b504460eb8733094a06ac1d7852512aa04441d981f312ce082c01a835b22021ea404c854d00f2126407b823701aa241a252c4ef02220ebc10283b311d60d6c85484a489df06dc08883af041e082c10288eb09de18f47cf802b01662f1415d8f248c7b23ac1d78205094a0442277c01d009e035401c86c90d8a1bdc6da8def218d12960278d828223075c1d9811120f63b020f0c3711d8641cc2f484d10b7e129469b828e82230ebc08881f309de0784292c1f31cf62554107820b1dde3e7c05984c90b423e3414741e1806a42fc07b83c503c113be08885251dde0dfc0f98955075e083c1d9863d07363dcc20484ef1fb6092c46fc35b016e0cec153837d0a9605fa31ec1110a4a25541d7820b076615360f9835b067644041cb87a90132153403c41e183c22422088c733022113be204837f09263862088c8eb07660ebc0888eef20f2081431e84ef06b515362d1849d081e0dfc1be854d130113be475820512de294c1bf820f0416103c19d801d11d60df429984ef06ae37d431780cd00721b146da902f1ba518f66c48c5882230ebc0888f9f005602cc107820b178a0aec02e8f250b8e18f484b898314f118f64c18a768b8f0dcc02080ca83c30ee446f41118b42044402281e104962a1401541e18222011447583af040a294c1bf85a1041e08bc0158099016e103c13d8273056a078424e863d13020cfc1bc855d1dbd07861bf801d0c961acc33885c70b6a171429a83c71dbe078421b463d86fe0df42a78980822323ac1d78205041e082c1d9811106e60da41028a530b420d6400e822f0c7a127401589811b822434326852309ea172c1e38431019a00e436486c50dee36d41a183b913b5294e00e90bf1b6e00e436486c50dee36d48528ecb178d044600e811109560d1439087230dee1b2c01c80db13b72f1c5dc463d86ea0dcc1b48b1d0c96158c21b84c70a2a0f1c4ed86b2875f075c52983af12aa0294023839b06d23b5402a801d09c6354431e804f1a72354c23c83d10df60ec44c1806f1a9518f61cd8369003a18f2529c3af008e0dd41b48ed507663ac41ad43af9daa0ecc7608eb3008600d4777802b01660ebc5298201048a09042d2902494a700ac059804707363b547778f9f07be0dc4712837506e60da4021801d0b42092417f832d00ba005c529814e875f3acc01580a5008e0e6c1b48ed500aa00741d7863d98b6313c635847507a21bec1d883b500de318a1d7ceb3005602cc023839b1daa3bbc7cf83df06e238941ba837306d20e1c02183b3003a23ac2d0824905fe0cb402e8017028e053c39087230dee1b2c01c80cd1e36032431e8c5c829f0d141a184ab0762158c7c683af0c8e1904726814f0ba13c6e02e80cd1e3a03242b18ec7095614541a286b11b6a11ac89c4eb39daa0ecc7598ec1836e0d6a759ced507663acc1ad4db79b6e2ee2759ce231d33168472ccbbf005537061b98369003a12ac2ae834513023702507c109141d2c761ba8369003a00d406680f70072192c3628b1d0ac5388e02a84e31aa125e661084b518ee416c62743b383ae0eca498c043025e09021d9c3b3005e25e47dc43b383ae0ecc4988979846a08b44bc4d8b815600b2498c9310766364c777804f040a3634475896f1b16374e8348bb89b17081400e902f0e421c8c37b86cb0072036c5e3cf21179525be6398c1f1aca2f1a498c3b3040a364c6c6801d11d6362c0ca822d0466388c40e896f0232047c49880390d92389480c86f7153a3c845834d8b91d636346c983b3040a3bbc6c1c01d09c6360a6c4cc5d18323c6c8174b019aba32a478d8d8894ff010c01982450482168c2c743b383ae2c0402780431b2636341d981950366069c53f43b39b16010c76a8d9311d63bbc0198099177e02dc13b82ad056a13cc1208555128e0eca580c04707360dc40218ed51b263634475802f032a06cc0d388f5197e38941ef8b01194e32ac64c8f0919492c068568b011c99362e023839b1daa364c6c68055003a23ac72c8d8b1aa23bbc0ca804f1aba32a469c8d591ba632a46ce8d589cb331c462d8c2118ee31ac23a906e94ff29fc8568a5f14ba393253fca7f14fa3932711cc19219e42aa70cc64b1301374e0048eb29b17007406780390d8a36d40278d89995240bc6ac4d83a1b22f4c5e18c069acb3c846b1c6ef1c913546602804f179134ce0f685291c312f0e01c8d8b1e41243615a849d1785241e483812512192f662448d62979b122c6a34bc58b7a374a47ec2010481111648688fd088a242a5e1ce030c2a17942174bbf80860924542c09914e30ab405b4a6d9ada35a479d8d6480bf0efc02f808694d70ed46594a6987720ed46054a5b835605fc4aa825b1f5127ce1448277016d26ce0f98966933f001c77949678b4206b426490d521351eee0eb84e28e97038460547119f1e125a2b3c5a10aca159c760824b048a14cc6cb8d750a451b36886808b04b20a3a31ec2b70385151e00e80e1219618ec72c430586fe3c9471c83050a8b0aec3b385350ac514f632e89f28a5b) (ReplayFast.packedGroup 6 0x7d44758b5d148e25540d581f30a96082c4984321864201840208f0503ea01547af8b2116ae2d4c724834188ea27d2190c06100823c140fa805513660c845a98b2116a22d5c23a83d1226e029483b406180820184182d0a90c7a392a05acffd060a3bfa030c153008202d40db81a7036642dc07e8045008608b411a83411d8641cc12c80610bd20a3c2df84d0816b010405a8e5086830dd41b98369216e03f402180cb0f024224314908d0462158a05ac397214e010405a820b1f71053e32e89fa816b1684020837303ea015405a8a171f1a07440a4854e816b42dc07e9077016a02b46c28bc504b21e02088c7210dee07447904041829e01040fa8055022206ac0d98a1f143a425a088c14f0222010402381f500aa3e7c2928a52822304440a781f500aa23ac03c8b5c83c339ec50e4111829e07d402a807916422d4c59b848f12dd015e1ad8a850065010602b81c703ea01544758387072e0e6c08880411dde11540d58b5d16a62cdc5ab81e121d2168c11a873f0e6e010c3c7875701f20d0222ac11100823bbc0d381b3032a0dc471281f507360e5c1c38057038e0154475815303c2168c11a8043004611545cb8b9317061bbe25a905a88ab1bbc39c871b205e28fc72641e19dde069c0d983711c4a078410790d7008501060888057038e06dc2d080410489044602a81f5072e0e6c4b3814f00aa07d41cb839b00f22c845a88111166d0d065ac8b51166e2d5c5af84d908fa19742ba836508a9053e0e8805780ae053c023820f008a07d4854805506823bbc1ad81ab197e294c0a489468683011c107820503ea01540db85a11f3e1494529802314f23c8451e86f3095636d47c6834106863d0c1da8a3494f3011c10788eb148e29147a14a77808e083c5198a311e85294e023820f143e28747a14a3d80463d3c790434186fe06dc01580b31f3e1684023820f215223ac7c68f430b9a38946ba83790a463c342b1414f80ae053c020c3711c4a0dcc105820f00820c14015852509de16fc0a8805d1afa0312182c3711c4a06ac0d981b7045a08d40f0414f80ae0dc4712839b06ea0dcc1b48387215207d402a88eb00860d040db85a11d620c140158f9f0492029405983df00ba0c3c2c78017029e2d745a48ba1172e2ea45c5848f22691d2601186fa829f051c07c83370e92053c0118b5516a22d5c59b852f07a21d623a4c3370e3e1b6439086f70e3214bc0e18709056e03240668a3d024e1d2423c8b90947b2d0c2008b408e9331a409343418086015c85481f500aa23ac777835b032a06ac65f834116ba42b45d7434187360f7c47588f503560d6c02a834116b22d447848b56868301540a4810b128d0c16021839b06e60dc41b48057215207d402a88eb036e16840158249014a0174037858f1e4a03ac18280170762192c15b84ab028e10d423583410e3e28f43a48ba91dfa2e2a51ecebf0e4128e612e816080af01e402b49db9e761cdc85148f7891211bc5a14767891241ba2a7c25d0956367a02bc05503ea015c475854f008e011410288f7021a1d9a47bc10d11ed241e1da8b2a91ef241c47b838d07262e42483cb4916662e847ab8ba891ef0cdc6b28b2b165a05242978e968a9f01540fa80570736153c3b3cb3716422d547ab8b568a9f23ac02a81f5072e0e6c4b3854500ae153c2b387210dee2bd402a81f500ae0e6c1cb89670a9e0524483454f91d601540fa837506e60da40db85a10c8a23dc021820501ee031c3b385630956153a47bc1b70b42010472c405780ae01e64d981f31b1a0d6c03c8ed480af07d402a88eb00ae2cdc5ae8b2116a623dc022810d16ae11f44b7d107214523de0fa805516422cdc1cb839b16a204463a58b5680af103c1bf81f500aa23ac02b8047008a08140868109022223da484d02f1b6a1cec87448f78ace1c8437b8f211d462e5c2a2852720e1159e0118343205e0ee4597411191d601540fa80471b260d644b38545040a008c790854f0de612ac6da81108a8b24245a4411183ea01541a183b10222392450a411186fe011c6c98359036e159c2d08f8d11d604447438563085e14cc24e8d7511ed015e02a81f5072e015c0a4839b06b6259c483854500c2387a2a2c20f06fe171c3b382bb21121514118908c920f07d402a8043021604244a3890692cf259c59f4947832a367451e8a3f0f5d241e1ad81f500aa23ac53f8033016e0ad45df82770b4615542798947165e2ebc8268bb080af0dd42d081b70c8a0e6c207837f03ea0154475896f040a01042a784ab0a8a158c06385c70c9610ac6e180cd00ae241c59f8dbf1651241e483848f1b7e2ccc59690851669241e5a48907163d25be0db8e9892cf2ca45c18b91121b11e40e0490996662ea43a58b8a864728ec51c8323209a2eaa483d04d1695237e1c6838b17511d2e24781c08ddf0e7c37790e909222eaa377cb4b20fe2d0a2a7c023068a1bbc2a74645841e010c17f82488a9f05247908d9f04ba2cca1d9c42901110446322864d0a9e414a02ac11100aa39fc8548ec10765152e85b89551cf6361202ac0550a96237c3a581d7003a00e45348dfa8e97036c3a548df9e66044231ecec11cfd153612e8d9e8a9704441d98c9d03ae168408881b7216e41dc05a80ad075e082c5e282bb1ca206dc00e837106e6389469d84ab068a1c8c3658d7b21810ebe021812f0491))) (q (q (ReplayFast.packedGroup 6 0x41ac5c1802320b5070603080b51dde06cc0ca90a900aa07041908a1f143a2d4459b8b591eea13642588b570647140487487750e75070603080b51dde06cc020805516b629045218f7508a902d603090a900aa06dc0158f9f014a02cc05a8b53146628c45c18a77167e008c7ba836906e62e4423c83d10df60ec41da8b8f01d63c7a05ac061036e00ac05980a51f3e01048548055071a02d45ad8a1f143a2d4459b8a531eea123c1b4837316ae0e7c1e8841d0e762d543a383f900ba03ac1d8808b207210da05ac023064201840db802b016602947cf8041215201545208a43168e2e247ba8e87091e2e9c1b483d10df60ec41da806f173d01860308955016a3ab447c836906be04460948044816b01840d58955016a01544758b97022207045a480ad14a2429a0e0c0b511d60154599802100822ecc0888baf1fa636d439d90e90e662ea2088c8eb016a01545228a4700c225541a090b70a9a3612030c061016a23ac65588eb00c202d402a8b5d008233145ee81d90a5600845558aad1cee33040db81110056308c0569009216e082c57d411191d6018405a8bdd036e399c650848f03821ccc65d40b5816a3f3405a811112aa02b452881ab1b1a42dc782805511d61d84853854d1cea18f41918a17142a361231eca3314623612191ce491b6a1cec826839f22222eac23583230b4a3b222a6c1ab12aa3634744820b0a120eba088c0b500c201545908b531e0a01548888b56816b018405a811106be30645e987331a8243221afc3450c79044605a8061066e04441af85290c7a15345dc878121d21ce421c874a8c7b1ccc47c8369008a0dac0f88ead11d602e400b906d09aa255404c81ab1b1a01041ad8d7707ae0d5c12582a71ae242842dc84cc8a9b1ccc1c6863c8a97451460b905b183d0d7e05a80610082152c5ed8bc914b2295c47c8955035607c41b48381008a302c04c84891d0e428c153873902fe29a438d835e8a9702d40888061008223ac2a68ead11f225540d5836906d60e040228733019a00842a580b9002e135419b83c51c920ee41eb849918d21c6415a89e313ca253c27e8a6c8a9b0104610854d0e6632e22a6cf571a8232ca088c061068a04442a6877d0f031ccc5eb477d883a1d2e6a08bd48a9b04441a281b700560e34030863d07363dcc02380b7040a0ad4156838d1c9241343908db50f1e1cec73e839f0cb611ac247854d184918f67248db50e760e7c746848f183904461a28061008204445ed4345836e00bc0158ead11f20da4022809907ae35dc153834482231ccc088434583e2254c0bf4111804206dc017802b1cce01840208e4907721c7c36981111d5a23e40f880cd06d2296c0228511043702646bb824a8223308464f874b197102d60308055043602d45a98b29035600840888b9303b233a2088ce670e66259a05ac21b00aa0e3405a8111163e123c1cf87391c0a0d1459781d91b590d16102838d073e1cfc3c78f6b09ae1cec3a387370e4a1ce438d8e0500aa285c50a80611642255405281ab1b1a14a47338b27068a2cb47ba82b5054e0ab42b384ab0a221ec4789456782fe08c4291434587a23bcc74183fb00022cd430483450b4a3b9a088c055022115362d286b6816b018402a8047073602d458f8b2d21d21cdc3ab8353164206ac4aa804707362cb458f847d1daa2c9c02180f9071a0f445df84570b4a197459a40b5808e0e6c1c680550169086e0208055172a2cc4088c38d0e6602d2030c0611f9a0444717852b043504460888061008223ac63b8d5d1822052431e8d6d096a40bc38f8da70a9a00fc1c08d671d6e159a2a6c1c70a9918f602088eb036e399c6a2848f0382159e3998d6a82230c84088454f9ad21d9c6b0454b98d6318c252c46f077a10047e0411180c204441a985250efa0d6c83d802b07ae0a9c1028153008223ac25281d116011296030815300820ccc19b88eb071a152c3998d41078a39241dc87210e3236d437b8a6d0e7612d41cf899b12a231a40aa84a48a97303c5e48545891e2a4a292c0450f520da41ad803f045a00ba1a9ced500860d6c3be4111822214a4717821b89720184011804706d244b401f411180c206dc7338041066e086c1028111180a34e41c8852f1c921c643998d410e12354c2008d4a82231ccc03081b7005602947338023008204446068bfd1792123c1e886fb1a8229a2088c1111c91086e03081b70056029401180411d3a011c066839b01da086c1dc83430e3e1b4c12e8072843730346058bc914d23d52030c061043623ac02a8041176638bc7dc421b80aa23ac0308b9711d601540308b4900822ecc6d28db50e7643a410d8ba886832d2459980a7091e44dc1e687330a8a0e5c1ac835280c30c8429280611e0a010402a8b95174e2eb41a0902e8a4b0c8403081b7008201545ca8b311c9241343908bb50dee2c4c19385a5040a092c0e38f2088ab2d1c5d3890917590c86011896280c31ccc020805500c2159c3908e1706422e4c5ca81d51b590c8602a85671b6a1cec47588df016a2c7c8748b2c80c301541908b3f17222ca44b3847900c10e1e1cb8359079a0d4a190c04100aa0c845968b6d16610c86475805511be02d67248db50e763a341cf848f168501861cb8359123a0d4a020c05503ea010485b80610642419473f8a1f143a06cc0d380b48643015402080610642) (ReplayFast.packedGroup 6 0xbc0158f87006614a4020806103820e3429481b70082324461f848f1d220e7c69587390b4a1bc42678bbe838335040e0406984ba01a20e0c499078a3a3439c809b18721d54687409b8672026c2d285110a3610e46478e2107a207044f6409b88ea0f444f7406181360f7a019c041191a2fcc12e873317e630ec68c84791a8212641e28d17076e2662007c04100c2003c7828033169e2dd45bc8e8d0e721bc407e804303d62bd2019c06103b6003c030853b008202d4019804105163c141738e9117f10b9e79e8d2b01b63714746428b97e63cf46904033836e0c9c2d28e94801f0184020800f169e0754030800f006507b62678ed4806701045ba838d16762d3c59280d104ba00cc2d28b811c1e1c3c1fb40338e6601045928b4f04ba2cec0688b75091e029c05a8b7900660d641cf8b730e721cdc1e886cf0e4a42741a6403380822c945a7825d036e00cc7c38996801f018402080b5051632340078bf280b305240e1400f808230ec05381ed019e00e436287470da21b0439286c90dc2010456a8ad91e7a09740348073001a001c0078059077601540ae84af0e6634641c98479080a0b9c3d290411de60fec1c38d0c85170a2c0304321809e3052145c04103de013c5de8041016a013c06d80390d86096e39c8e8d02c31ccc61f4061808206dc030825b01e60584015425b836e168483b8161a16e361410583ae80c301040308d1d1886013c5be40618b42010405a81b71cce00ac5df820b02c22c945a78b3b0a5e018413c80d104ba0744399825a80c301040b08b75036e16840158bbf016a0a2c0304161836e16840158bbf040a010405a8161009e2ef460a81d7060b14bc06d8fc31d450a2e1eb80b70956011404b836906ea171c76d856284b701045b98b251676029c0db8b7907be0f4412d82051d461bcc3688729133e01a212dc645177e09245ef88e283c33c8464541618b4206dc0208c3b191a2fcc0e980cf014e00e436486c70dee1b647908205008e010c124839b01f20c3c7308d18816b02d4592801f169d02d600d801917a101867ba804100c22de45928b4f029209740e881610dc21cfc7464061809e01045de8c1503a6052402ac0db04ba360401c404191d601540208061016a0784145825b0b6616f42e08a47163603d40f8865707862c441da863f03b225f2145ca451c4e23e20f0c061016a07840748eac83c302d40308955016641940d5804100aa078412d8a4314660e3439983371466286c247839f0e723d9c1ff828b050e28ec20e805d146e38e40758a0e83c3054c5208a311432078489f848f071a071c255839f0e3a3c4a12dc061016a08b6794837112aa02cc0558f38816b0184854804111d602d407a822d04b60c141908c23198a2ab45558ca1196a14ac20d81b31eea43d465d432180460c1403080b5045a096c02088eb0836065419090471b4a1c84370832383aa3e0a190cb9d1ad90c1603080b5045a096c07a90a911d606dc0158f9f01660c146558c23155a2aac6508cb509123dd474383b506be32ea182c32100c202d4116825b01ea010447584b91b4a1c846da8e170e760c8c1828b07150e2c4424481d50a850c8e2e785bb0b9a2c3c71283c309a639e2190c061036e00ac05980a5016a08b412d80f5215201044758c771aba2c6458d8d67198a35142448f7500460ed479f8d6a845b39fc0778e9d045a00ea12dc06121520104475825b06820ccc19083230a022a7422a45018b862a8c54c8e250962140222ac323016a096c1a0832100c203d4854841b032a06cc7ba833720d6329c6518c99194a136479d877288373bbc0304323816a096c1a0832100c203d48548eef032a1ccc191838d0a520cdc22a84b10a9612241cf87391c0a1c6c20d8f668a97305c60e854b08021daa22accb7183e10e439c90e8864732c460d8c9b195e12c426c83228683096c03080b501ea01040db834108aa0c1430285b30b7a16fc2e08601153a297c55083c309a6148c24483b50b4a127c3278aaf0c6e279a22ac0f50b9e16ec2e48e25153e0f0c31f83b50cae22721a0c32104b50c1603081b7005602cc7cf83050169096e05a806101ea010419b83411dde06cc12d8aa9154e32cc6108ca91eea12244ed8cb884b70d0403090a911d63bbc47a81b300820ccc05a80f5066e153c12d8b051a9635647ba902f140e354a12dc04100c242a41a0833311d63bbc47a854f0046065405a80f508aa096c58b87671619153e58a8af31c4a12d4280c4d91175096e0d98f750046018407a80410a9e06cc7ba8023032a018407a8041066e23ac23e906f14da1b6c38c83430762096c3d7820f01d23a7212dc1491fea096c0e8815c88ab25e4638434180c202d407a90a9008206dc0158f9f01660d045548aa7193e29ac6598c2119523dd4743848919720d7e1ef849906d20f443bb434180c206dc01580b3014a02d407a90a90082008c1a08d3916062c1462d8d4b1eea0ed42428f3f1aa50d060118061016a03d4020838d225e0d045418b0d091244ea1a0c061036e00ac0598f9f060b3a1c1b48f6883830f444788159133902d602a88eb016a2914523804117662d740308e2f008607044758055016a2d740208bb31c5e011c1cd8ba9172e36946da873b21d22d220e0ced11d1502d605a830500c102d602080612152015405a8eef032a07045a98b951726)) (q (ReplayFast.packedGroup 6 0x2b5c0d58151008e010c1b880f9021606cc1228bf309de017471f424580323f3a0d9c52f07a20e4436486c10dee1c943ab8ef30696115c0048573037d05460208ad7040a05445f98019019e00e4364875d0d81003e02088eb001e2bac0078041036609147e68a2a848b003c02081b31e0a2b8456d910115a62a5c12280b515c509160208f0515c206dc73f8a4f03a607847998adc8367003c0208a970b7e16cc53381b3145607d4269824505171ccc570424580822b6c0fa8ae714ce4404569839108fa09140e18ae2848b010456d8a6708fa10ec8808ad30c06181c0db8f8d0b4a0f4424e853d15d906ce0078041009e2b6a007c04111d6003c574800f03660914118804111d6325c6898b7f072e3b5483d81f51eca0814105802b1a62399c0ea8d85223a34bc62286f71b5e12cc247873f0ef2150a122c1b3001e091402088eb1fc2344a122c245001e0104475804f188909160078231808223ac68f41c383aa14ac2598feb073d06ce19c800f008223ac1188bf7038606cc6948c45071e09145bf80f503ea349469884010a563fb2122c8eb008231140278d1e846323ac020800f04622dfc1228fcd18890916475804103ea34c412287331a5109162958d4121ea3492118c8eb0082003c64b8d1f03a623ac020804f188a3c146948f331a4a078606e8e1b154a1b1a007c00f008207847128e2706e2011c1188f69144d08c61028a950036074c79086f70d92094c12c8ad70072013c0668da114c907861298041152a29340f08a271c4a389c1b8803f008e08c412e884c83c301040f08ad6841f013c53241e184aa0964020804f14ca03f402283730195015e1c8865d08ee0f4422b400f801e015c07481511d39015e00781b300ae42a40208b73001e06cc02b800f036642a40208c39215201040278d0c8367070c85490b71cfe3a2c3d781b31da2225a0e1c39b1ee63dd413a8f4282bf006c78740578082015c59d8041169e003c020873316f201745ba815107a2011c021837101f2042c0848017016a1ebc0a38b7b03c214bc1c883390eb2057c5bb910f038507860e381d5048a16845be415f8dee1cfc87440578082015c0078151008e0dc402e80170086051c1cd80f90082006c29781d303c2057c0df86f70d9200e40e080d5187507861938d1882bf057c0e0c52f0672013c74687390de210e40e1910f1879057e2978391067230ec23c83d10eb2345c79282b703861bcc37a87290eb60d2c2b9845682a342a4105820f09de06dc3d7835b1b1500ce7f08b72801f00cc00780fd0f520d6c85b8d428067070401981f5008232540f081c1006607d40078041191a0ccc0af8353182a2f441c683970f5241ec102848f014e0e7c39f873b0f1e1d1c7b584d706ae0f341fd84f909fa054422d895c83c30704007800a838307840078033038207d4020833302be0d4c68e8bf501e61ea483d8205071a00ac1eb82a7055a0ad412581c706821e4c12e89a283c3003c01981c10966057c3998151a0f600ac3d483d7056a0ab404c8353041e082c1cb833b03ea0ccc02088eb1a8212640a88017017200ec11889fd1376282476481e10d0e311a0a8c4d502a23bac1ab41e193fa04944dd41c183ea010469680411a360e34294804118820d4c0a481d5040a123c0e081be82bf0d6c1a990190a4900ce020815f169e0744019415f8082057c64680410641057e0e98032816b07847854033808200cc5a78057982a013c6464033808202d4007828b071a00cc1cb8ed505ce2c945bd8b3b15ea052437980570dbe1d1c26b8357079a123c05383fb09f213f40af42e79daa081402080b5009e0c145de403385160e34007804100662dec5b984d900ae0104023839b16f22dcc26c833916760e3487487390e7e1cdc3c787251df214bc77684490ae9015e1028af50de214bc7bd403385160104019800f05ce0d7c0218047073601040278c43021604243d78c3f06b60f7c02b824908ea0f442d1849d138d0b9e10282e7069a0d7e0278c38869b0e3426c83418a5e4014790428b808202d45ba8c3b17e6033c1458ed5040a2f0a145c04116ea30ec5f9800f016a34341458041008e0e6c68c80cf0082346c01c86c10e4a3c2a145c0411a3634341028f210de61ca477c83d103db1ccc68c41e18e5238c2019c041006607540ed8b4e80670104007803303c20b9c1a6852909663c4c3bc8daf03d90786020800f00660d041cd8047040a0a2c17384b31e261de46d7878513a207821a0c2e706823c4c259834d86422d3a1a0c38d0ef2385c392873f068243a461c83391b9e428c26c843d06950d065bc8327809e30fa173cb7b009e3102145c0b50a52324c5a78c1517a2322c067839109b200e466185768137205c0ac88248067346c5ba8c3b191a2fcc25980cf1a65003e0db800f005626440db800f005e00ac73381f5008200cc0e3803f06d20dac1b68381008a011c1e283d7040a082c15682a7049603cc2d2849f05160e340f5839f0e7e1e3c73e865b0136118c7ec85cb07563a4a04dc28b0a5201841738e8d0e721cfc04d878f1d063452173c1d519210a2e0ea8c8c806706dc007802b014a399c0fa804100662fd464a80f31a22310c5df852f029208140df86f30da21ca41458069803e0344034428b800e3bcc80741eb891e120461e4033801e1ccc01941c18df20e7a019c1b71cce) (ReplayFast.packedGroup 6 0x536262814c894f01747a540678bbe019a249c1f32135115e0e08a6e88ab0c14581443d87261e2a21cc05d1e960202219c0fd083b416476e441b86722be2208c1b11ccd0d366dc825882c313040b0414d829a13a41a6440d86ea158a202c253054a3872201c1e313050fee2c0830b0cd50fde0f78f5286a73d9410b420b86a6082c4b243db87b62ddc1db8b2487b70ee448343d7846a39b21ddc9bd07760ece33e83b2877719d44df43b38d0628421d7c30921050e961d280f309662d3a1d2c4b1096a2d6a1c3c23517490d7e3258efa86ab0dfc7c2418f831e129c278429583921cb212fc3a507bd033e15785e30d5a1852033c29500ce097a03ac5fd094201d2040c3c500ba14e41a9820b12b6033c04080ab051e25940a5817b002e17bc71b40cf878a01744ad8f0707860e9c06743538b6610ca165c90305960d4c48782bf12210d4e16882c51229026604c8044869b14cc25443458bca1852193c1c115ad0c861b88046860b32f40e042e783e606b4264817e858f065c1aa428b870636ea12dc53106fe3e8a12bc25704a613247ad4259801200120e0c2590382014c0288a1884b3070410c827f04fa09cc129805314ca00147138e251b7200f401f837114ba0ca40e3804702923d4410b8a7d0b26092c420825d01d22922125c25504a609164268231857a218a0e0c009038108b60a4821b803e28e20f8c37f1e2107ae108839d0a62165c2c541c194c207ac53081f1149607045618ab31eae350455f420f867638920f8ca61009e44bc51041c183822afc13e8273041e0ca40f882551c4a2acc1da8859057a21b2107c1c1041716ec2e783c283830704530827d04e6094c12c849306622b3410580a5014e292c1d98084841707c40e08a6104e60a0412a820b1e4a02da105c25504a60c5447088e511d20b1c21588d683e3298413982570502094c12c804f144206d471380171dae00f48a58841024242bc3e041c194c207040f5c04f1441070653085c90b7609f4139832903d603d455f84890382195c0f6c0e91f7907ae13e8273065229841298e25156600146dc8fd71092049442041c184aa094c0e081eb13520af44d041eb84aa094c16182d51325070612a8253132a269c16489b8836b09fc13e825704b2005c1b88217008d06ce0eb8fae82c3131c77841519a9e11cc6ab410b898e1032067c2bb019101e621c87390b05010624489f51d95003e0868410801323ac020800915d6033c08580790012003c6c681ab12aa01044758d13188a0e5c3d48ed521520d6404c83d704160ab4153804f16fe23e40f8817f02ee092c762814d1f5a0d5c39985b907b5042e0858079801201044758ae900f1042e06783490012003c6c6804111d62ba4622804f16fe23e41b48f290365033e1188009808200248808ad30216033c0049101001e06ac02090a7036a2b9a085c10b07220ce40078955019e41947828009220217dc6c681ab02a6010410c8a1315c2293c85384751d1a1ce439b873b1ece1d1c0b0410b8012010456d40cf80120104297910115a60e4419c8a67001e2b6c0278a2b11f20e0456e8489073e1ce421c828a8013003c4aa8041001202b4528807915a2003c4aa80091e0a02b45288061035636340208079227e38941228adf0a220f444524079801e25540568a51216e06ac6c2854d214d00260858009001e06ac4aa8041038201e459d8db91d5a23e40f88c43019a0da41c08047008a3d947948c3d041602645de828f054e07ac1db817f214612ac39c81d9209d01e6004800f0356255402080cf03da054403c8db91d5a07c468880f304361ea203cc00f008201e20f6c041001e06ac0e08eef1e520da41ba88f91d622df20a8c349001e36340a881b3868a0d6a0a8c0cf0082003c004807980f22df2067c041001e06ac00481c1036605448548f29019e2dca0a8c041001e06ac00481c10366042c4aa8d8d11d6054475688f903e20d141b48047008a3d941058099051e0d6c6bb82a7049605dc0bf814d09aa3eb439983570b7235c20a8c00f035625540208b730f523b541eb8205054e123c851873903b205420e0ce7b03e2289a0d9c00f045a06cc19c810b0a520e34004800f1b1a06ac4aa8153008208641a28a29144a2c94247839f0e721cfc39b873b158a1e3c3a3816116f20e6c7ba8047055a0a9c15a82050aee054426b81c712a6159a0b0c72509ee0ce41a480a508760f4420284031de601841a583f9004e136c1dd87310eca1bac25f819b12ae14444ac410b808230ec0048161001e010408580791a390586294800900821ccc68c800f00822dd447c83811a2e07643aa410b801e010456b8b751e52033e1b488f880130024067800f03562554020810b18721ea476a90a907ae081403c82a71886076c12d81519c0a1bc45f68f128013033c020820f0012003c0d580410216310c0a88f2921023bba0a8c079001d0026020800902c2042e02780ce8013033c02081db02163a3439b87251de600240e0410b819e013c02081db177a006423a8151200d033e085800f035625540208d0d18761ea476a90a907ae08145f98079054e00640678d1d203e076c74286c909561bdc564410b821607b2122ce7b03e643aa0f6c04103d906ce1a48f35001d054629786c90d8206cc37b872501f23bcc02180090ef5042e0208c3b03ae010423c800f0a5e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a244a2836b007e36e40e38c25058e31d42c983a318f125160298945043225040e08371151a311c1978879045236e40228f65008e20346128189058e085c7328c74928b08644a08053000a311a4a1c009006925061b88e50926b225444d8931867a0cec1fa83e90f8e3f6444947db8fb62154167887c91f723ec58f492d82d2005a0afc0db02bd07c620781f0896f121c25b491d811a3e840424915871641fa481c90301aa03640688b2a8e7b1a8439e491187722ffa487c5570d3a19523c2c2b10f09194631185e10d161942484c42d1d5d1ede155823f0f6d241e11b8b86920742fc58f80df16812406314865691f72cec5a58b3f209a2d2247cc83d0d0620ea478d0f1002214e214ec29d033a1c0403348e9816e0a1419648e5885a24fa471c38d21e523862ea860c91af04d472d4897855608e419447c185460ca23d8c185033d1ebe151832a815302a402447a58a220d6a278c587032216320c7c18f09e20cfc00b479d8a62164c2c347938b3e19042b143bb8776185630a879d16b51e2e0b085008f0b062439647819402280c34189b68efb0d7c2cf810b1c551dee081905e8eef1e1c74146ef832e1bba3bac137206d0586205837302c11dce24090a28ed70bec17f80ca8ecf0b5442647658bd60f0a3aec6410c8e38da3adc2fb1b55117e22f8fe48ea3061c2b984dc843f060c10f81988e9b10041c98f908a4f0ef419b841f0e9a1d443848db50a4e3af470a414588de10040a2466b8d2e19aa30fc21909770014621441989563b3a1d1c38d00460cdc10384a90a5e0d0414a8a3d0de61bdc37884db097636d439f878706860e7c2bc83a3083210fc30f89888e973f5405b41d98a56076449a449f876a3fa438f8da70e66014461780e11d410e662988499093e0e642ca8e4e8e8f2404114891a8e7b0abc309473186123aa2396c3091cc50a360bc90208513179483040b184a60124144828d1f0e02c472d45718bce408a135c5e7055209aa29ecfd50091114629e8de90ad10d860e58fa686970f441b2836108ea1cb43ad84510ae23a347c0834a8e5b1cf47464729860a2b5a38ec42707851c3e00485968e07083c57746f989ae3daa37ac133008918ae1828aee836b00240da432389f60c8a2e6c47308a50c9e37687ad207d06d619381b48b3728c402684568b2f0c1455d43278b2e0c9c2e680090b35173637c80510c55165e1938597060a28c455d839d009a394422b4327864e17342dd827f04fa09cc10784f10dea07d41c185951b720c1401f8613065606ec54d8abb16122bfc2aa8313032e25144a084f912851bd67e681c10c57096456b459b800a2aca193c5930b36096476b83271c4e404c094803c8b37164c2cd862b0df2096437a46f984b2289a37ac051156518ae0028ad68b8f18ac2e340c3985e030c61643318012198419846e38c6238da36dc36b0ad2134a36cc2fd046e0cc2356c0f9008519a60108e15077a3ffa315c62b14c60144539466185fe0bf4021465980a23472327cc3119ce013c5b54645990e3e5c63d463d8966333a317c00519a10c0e1818b671682014c5c74303860630b40288c548c5701340278abc8777073c1dd4615839a0eea2e3ca1b1446014c5194303809a013c671404986060024153804905060ca4097813520b2031a2dbc44705f21982024c2a70b6e0122061c47308de30aa024c5c705fe030c18180488bef04ec4ee45cf8706158a2e3c2a700120ca45ef85b30b8d030e0048303054e0bf41948bdf025e04d42d980c304d1172e76b82168b930e5447d452d925a19d44974049818e0dcc024436f86de14b22e3c0af04d1171630086030d61170e31d86391a45170621b849e8b6f04d481a44ff919613fc4064303854e0bec18185c104cd0c0e15382fb05760c0c2da82690b7a16dc82a82a706520dc412982a7212d0c0e09781350b860bec6de837306ee0db418145c3854e0bec13485c18b6a0aea2dfc1e51a4d16de0a5865889e70d2426c83d109e601844e4454f880211bc2a745679e463b2a1fcc74707f1153e06e80190a9b0ef47e045058a0a3e922a5c39d1c5a00b40178f6501322b922a1c16f098914f631586688a4b0cdc79d4501873a368a274c45b1e8110562da841489ab172c2db83c2882b1714269432382b2002a181c2bb00ba105431740fb86461b8c381403581f62dc401a8cff19da013c7828c36806b0c0c01a8ce1072e33b4027804501fa30da01ac03506072dc407dc0fb17e203a47de800519a900d6676803501f62fc45668acf060613540578e4b1cfe342c05a8d050a323aac0dc90130352335470e800509cb01140fc8ec289ab0d2407d8bf1159a2b3c7258e7f12ee3c0a07dc0fb19a90c0e0278c3681f703ec26a84e51a8233da07dcced09ca33dc0108acd159e103c07380fb1e0a394487680fd19fe0e741cb80431a16338418183b907a211d405a86fb1a0a029452a44e599da1ccc67f846f0e6633fc2728b7108020ef401083371d963f0438c8401019a00f41c18ced1a120e2c7b644e5806a13547828cff08022dc406e83bd004211b47e044d5986e2dc40278cec899f08546bc44c5854a40e21d7c189075d130612982a5051d0eee6e48dc687670eec4de83b313810eee32d83ba86bf0dfc1af41a5834a139225fc12b229512c60898c688913122463744af86723bb2254c1c92021) (q (ReplayFast.packedGroup 6 0x33c4608159133e142446384a11f6a1b9437387690ebe1d443cf84bd107a15bc29d82370b55033e04789410cb62914288899e811f250410f808f03320a2444c8ee9053221442ef8707019e13dc149888e853325040478199051222642ee821f0e0e033c27b888b05270f2c2868941119a17ec30e884d117a2034461824d02b212840c28293203622941d086bf0ec618e425e4293909a0a743e64199919a19dc459408f843e3824447850f14b6087c70489410cee023c44282891101023e4a08677043e0abc2fd833d0676221438384f70a0e14744448801030a3ba4421824d052605640cc888307ba406c274808f0f8a1fbc03382f90dfd06660ac8293030a250433b888505321bb41f381990f8a08642fb42998ee21d444838832843f012c43c809394b221aa025c9410096196c33c868312aa2964447404b861e250402588d5012625e446882991182087c27b84f9137a262210fc04b11aa250404989db061e234414d8299118225f44dc88a912f20cf419d82dd0b020aa447c87710dda0fb41f2835b0fa2227428f879b132221440ac821e85bb012c46a89410126276c46889b911520cf47a6886707da0f943e8889d0f360af442842a992f215bc2c0857d11f226240c384dc85330c3c049829912fa250214cc09312820c3c4bc833b0f49024e02580930a1e2332049c04b01262332144c33d00260a242f28345149a0aa452540938096024c28d888e8127012c46a8093118e1e5444783cb10a2230400a881102f60c8a049c507137901d628d905080972504342804b00ea284c4f683fb0c5a0b0c42e407580960b6c50c87e500ea1d9c52c884b112226e41fd85b50c3618b48308e011002220444387c51106215c4448299030a177404985ff0742093c175870480eb250419f833d0bc6143c545895480970b6c50c8941009626743f28a8900ea255452c889080eb0de41b8833b137228dc16e866d0c36162403a85030a1e162a2c4c371020e2964286858880eb15bc44588011102221c44188570afa17741d0824f00ea2222544c3cb112219b42da8e01111526764a08685142627b481d8a8d133a22b4287ca890a1d2a364a089ed0a3622124cec4ab100e00543ca89bd02f6212419188ae8fcb0cf42f28a4d0fca0f0a287cdd70a1e2672545cdcb0586218a3b3cee90ecd2a262aa8a6c949b0cf42148a4c950b0cfc19d88890a1620021ebc1bd11f10c2e0c0894112f20cfc19d84f51312061c0c288f913220c2c1eb466d861a19b2541c5f30791299652f8878878f17941e349ed919a1a14459497594ca25d2064c3770026032451b80c48d0727b4341867d11a92a0643783e910e529fe2f5833d078529f60da887894f30b4c4274a778bda384a50ac1bd142929be7b78a6d867e178c28784cc933300544cc817c94d7250421585ed1bbe2992534c8b30d0e232a533c895116a0fcc1f287cb20362282532ca65117219f445a4a658d0e19fc4694a61900e19fc4094a5f919e19fc4594a5d8cfe21a252dc88714b30cec52bc51b06b52956290886a94a721bc4dcc33d067626e2528c1d518f5293e1b88045008e160416e4a4d8bca0f0a3f2c94106ee0dac19e80130fca10dc34187e305123ba42f28a4b810a0f1a524c01306ee0312522c8cb119e19d44664407802a0abc2034967802a17a44b34a4386f20dc4128c2fd04a1290607480eb065a409417d904a947f0dac01e4a35946a0cba51ec36b007e08f41974a39807a07fa51bc45d1ba928d611b8320937b0cfc19d89bc8cb319645be453f917a14fc46644ff89fe22f2514c1951441289e09a802a944b289451388b90cea22da513c67b0d022352512c8d111a619dc45a46f586e21bd2510c33b214d287e112881a90970cfc19d857f1ae909be05d804483430dc4022419b834209bc0cd409b813605540ab884a943b3c640654a1992821a0c16189ed142b3c644324a139426235433f88b694271a1433c88b893b7276c4688687116d27764ee882b0aae232a4eec67d13ba20ba507c3e511412826403867f101a273c4094a078e3a2262500c86513f70af442749f58aae21e238ec5eb0e3927b6469867911a1278e28d880093bb1a0c33e88d50aae233a025c3710095271e004877f138d276e3418685116927461f2886e8ed71dac19549c985f6032a4e3c32b06e20bf417f804a937b15f427649bb84ee36ca4dcc45907b126a60b881ba932b265446549a78c06188c71b49a390f613e443a49a196c207745a7499f911a223c33a889091f323e44184991932220424cec33f002a3ecc4cdc5e309a126666eb8176932f232c461899589fa2032309c2730b76184a4c9c35b111526264c488c693231ffc341880e93132314341887692fb21ac4468683111d08c6314823092f32334465868310f125de4bb88b282530ddc0098129019525de4668681119525be424867f10a5122e245887292ab233c33c88cc928b22341f48882928725545cc418b831613d24a0c945128225544a149678bda05ea4aac009006a014c0288b4a928725144a08b9918be01344a14945928a250462f895506d63da46a087331812353c7ab8d5692c707d4197495d8be609b24acc84112af0b2442a49559a4225164a2894292a7254440d82c51081254615f82bd102d251e3e182bf0f7d25164a0821900a6311c002894100a6311c19d8c531516) (ReplayFast.packedGroup 6 0x2334097c2a1025e223a104c93504120fcc1f888b484131f2c10487ce843f0b3c3e4821f0f8d0b3e167821f07d62252167c8a107e2224a141c2cf050622841fa88a6859f1f2c3e783e90f9102861bb833d06e20cec1ec83dd0142119a158c1891fcd0aa619e833b01420f8214ec37706e20404233428387da0fac45a421f87ce0f8c3e5412f853a0cec1ad812e830f00b43c28044825f00b4097829d10d60dc402382b1070e0b54421816f05b22072097c2a1001200b40da8371030e0bf416f8045025e171c3c241878542002414e82a90cb60aac016833f0676142c0ca837906e216442d482831b2201d4355861d0ce606d4542888d1066061c2b982cf0f721db47d5888705c6132c10f428385420aac14182e3801200b41bb80130652235c09780c485bf0dac46b803c859f15cc17b42a9853a0cec154835b11210aa614e833b06b601d434c8693005a0cec446888507de220429b894485430a74344412385420484091887285431f0c09287ca853b0a8414e80748543147c447429d8b3200241b880471eca39b214cc8d111c2230214bc29b06321c4c3d3860d0ba6175446042939bc60c62138c353008d08d611a83208097012c03a887c811f01d404788d4845f0de41b5833f045e178c0b88270851b213416a887884e315a4266424f8a7e20a2126c8d311560f9444f424b85aa0b0c41f423d8c6213dc43c88cf05da00bc28688c3030a189c11bc119023e1fcc05d87e0845f0cfc4cd4055803e015210fc3010531084e34c8a4e84130fbc49842018a6a1e4a0d2c1b50495024600c8090830719dc2db41378d4e40ca099c213034904c62f0873c82570ea422f40758c6601d202ac1e900a9032e00c90e6812307bc79e4075812201d406582ad0661032e09580cb0676404c1ad412b811e233c048807506020cb404788cf01220a8c42682c91e32218a065c88b0196024403a8941005e1edc4cf40cb81220abc03a808f065a0c0417d8ee910a60b24434409b813620243fd815b0fed02560c18185106d024610f8941009601d443d868110e61274025894110f61a04439809110820a5c126808f10fe116422e886f0fda255c04a804b10f617e44a08979011e21fc19f833d0c5a372c7a683fb0ade15f447c898905ea061c138876f1f560f9443a85ef10d90246047804b10fe250419f833d1dd221ec34088730122032c6e587da8197012c03a8ee910f62504340887301220ddc1b585f30b810246025808f10fe0244436887b13722742048c33d010610a4541407580960244065812b10e621e403a812d856a21ac28d861880eb21e43e1807507e221b203ac07510d504ae065804b01220a24047887f137221bc1b8812b02620112095c86d07ce1f0a065c091011e032c13e830105f60a6443485e70592214a065c0cb01220abc19540cb8196445451f8239144d032e047812b119e0c6c04882af019615b433540cb825602441bc836b06e20cec065822f0b16140c2b18091019608e420382008197032c0488ee91331032e048808f06ee004c81081331e32032c0478091204204cc78c8136825702440478377002a004c287823d047e0a34096812b143a04ce41782df10a504b609b8f19105e0b8c3f340cf825e04d45244091812225040678977148a04e406440cf9282033c3408237012204b41bb8013047a0a4c0994137826e1f5c1678818826f0b8c16687d8826728944118f19059a2172096c133025625dc3ef823d05c6208a048c941019e1a04047804b10fe21cc048812d0191024602580cf12821a0443981370f860a7442a824f0542023c43f8237043217e43f6809105e2082418582f10122093c1508979043217e413886eb05521ffc11d823507ae206a154c2a10c16067a104c9790ade16042be88f90412262214ec08f009621fc6ea845907da21ba09bc941019e1a040258873011e04dc43f42379282033c340808f009608dc43f8873053a375422c886f07da1f0c09bc13701910a7602582371282033c3408873011e21fc14e81370f860fb4529429d80961f6a11bc941019e1a041bb8013046e0a7437a87df019704ac065429d86ee004c14e89411e32289211bc941019e1a0411b82dd05520b8442442a982660aa216ec2fb0f5d0aa60668a48846f023c167886906021ebc170883e819f023c025887b11a60c0406782a30656012c43d8941046e04e409a8977047e00aa11bc04b10f6023c4698941046e03244bb4237847a08dc4158a151075033e025887b1282213c067832302720b744bb40cf909e012c43d808f11a60c044a0834512ee37b43bf832a811f012c4a0865b011e289452280cf0cea21ec154884f05f20d1609c832385c21f8a17cc9410cea213c19782dd847a0b7c41542a9811e012c4a080cf0cea21ec32d8a45144a0a8c37a86d90eb6250433a886510760cbc11e81bd1055033e4a0808f0cb628940258377002621f4067829d82660a4e09c80c4819f2504047865b148a2894025887d019e0a8c36c883d0526274c6ff82fb047a219c0de882c85272504047865b144a0a4c1bb836b0b810a4e067819905261a24016429986f20ddc14382fb0dc50a4e4a0865b011e033c0cc90131489066619e879a819f023c4a0865b148a033c0cc851f133d06664a0808f0cb61a244cf40cf9442204404788d110a2176414b804b10fa250432d8a4509ee))) (q (q (ReplayFast.packedGroup 6 0x37da098ca431cad046608c82b110720dc410280468233012c11c82331052422c41c81bd10c5039605480b100260ddc11f867305561daa058c04b067e0cf407288130c06188c08c8807101a06d42e885e1016104660728813060202a4339802b02763f6a072c80d015219cc02580e5100e04644078a3502760fcc3de411994b22002072c67b101e20344f1813081630fbc40740ad8eba07ea054c04b12821a9435380958d4222cc1f788ca811f0dc4736804680eb08a40928c2c809701d401780e50676295c0728075005e0cec3d2809500ea00ac80d88a7101e02a4047804b01ca005419e88bf09f602c40a9817b0f3602b444d819b07c61b9445a87690f6a1abc34c84df10f6234c1e89026816302a42508075012a203c27d808f0bb600ac80d88a70bfa0394017804b0162002408c817502ae07ec41541758676321c0cd8c7d151e1bb41e786350b61046603a8095101e0394017804b016200ac0048225044208a4415883b10f6092c10140ad80ea00241108229107621ec17e80ad0f8102a604a80e500ea00bc02581850162002400a880b118a1aac127851b10ee22ec30b822902ea05ec322409581ca01d4017804b030a00ac80d808f0ce6174c04a80a90232060c0c04185867614241ad4183853e061427e8327033d060645783e91145046604a80750056406c08c40a9812a01d4015901b0152046640283e9100d02c619d859f06b502a6114829f012a023c2e9804b0ce601d4015802f01ca002408c827d09ee1424288903f0f561bac1128221015222bc45682651f6a056417e815301622122054c04b0ce6023c2e9827d09ee40fc3d586eb00ea00bc07285110a12167c04a802b02320a7c0048221030206140ce81530306092c05481fd104902a60a9804b01ca1a6c304808f0ce600240ac80a903fe205a0c1c15303f620520c0c08f0096060c41b4119812a01d4015901b1501033e1f4886e812b023c2e980750056406c0258673005e039419d846b0d5e1a643d2835b09ee167c2cc8509012a033c14f903f0f561bac114886f10ea21dc7da8159108206641f2886c819f023c2e9804b0ce601d40728335101620143ff881305361874176860d0f461ed4813865f0892096407988e304cd0256047804b0ce601d404a87ff10260bb414b811f02321f543f482c301761ff204ac08f0ba6012c3398009053e40fc3d586eb033e060404a408f809619cc03a802f01ca0cec408808f0d521abc468887d06b61e9414f822909ee14241528298811f01d4015833d116e023c057901b11520fa41f188d1078e2272047c8b700ea012c01580e5011e1a4c468901b07d222a2047c8b7011e21f40928075102208a4004837706e2235411e80a108c630ba047c07500560024156808f06520dc47b2408f80ea033c015404b80ea00ac004804b055a023a133c5fd0676343456a84db07a61afa132c8350d5e20c20c1c67301ca00241b5884b10ee209c34d86ab119223142e9903f0f461ed40c187f104ca0bcc43080bb1471099621d84430552228a11ec43b088e110c3fa82a9115102a60fd8823105620bc82087a30f6a060c05487ea82eb05d431e80f282eb12d425c8d0081530bfc00982a304ce099419484bf0be602a404340e5856601d419e802b0f3601d4072901b005503964e580750566185c129817500960c8c19f833d0bce174433980e506f20ddc40688a511320f8c459869504790a061f288a482eb0acc03a80ad02e9023e705808e82eb0acc151800906520a140248280815b00ac056804881cb01d440682b300ea04bc151800906f20dac1128221105220e40ba82fd0652158c1b580e503fd0ace1b888cd109a0b8416487e104de218a04ac1bb01290a963d588c70dd61ec2150c00516c10a3600e8f30850301d4015427d80ea2882127c5e3005e00ac28a893c845f0de41b88013067613c40c78586825f2034114887880eb0024097832103120a84117807505fa213417082c90fc2218c05d85ca830f37dc1714075845e0a84097807505aa0b6443c417189ee264a03ac18700ea0a84097817105e906ee1b88352830f06ec03a853b064204bc0048379067e0dc413e8203049e1b6c19985190b66061a13ec0750a76002487c424b85fa0b7a0ddc22f00ea14ec1508321031204bc004833f04aa09cc2dd81bb09a6093c101824b06d600f413e827305020cf419d832905be04e401683dd0a420a0a117c075025e08bc1bc833f049e05cc2f886da845f01d429d800906d605bc74f8f69040501d6097837906d60acc2b1856900ea0a940ba407586d604bc1bc82b3054201d41468563045e0be2159c2f7051a0a8403a812f05660a9417cc6b31e32092a16ac81b05aa205a17bc3210312002417c424b84962562146c28d0642062400482ab05f20c840c48009055606ec17e812f06f20dac2b185690a3200b416f81f8851b0c840c4812f00120de41b5828d02e215a4185836b025e0de414681710ad20a8403a83210312002419181af05ed0a3609782a100ea0c6c191837906d6158c190800905190c8e30086030d650a360c4828d002a05f415282f686370de4097836b0ac60c840c4800906170aac17cc00515ce0bde22a8371008a001470e8cd12002347217ac24f051b05bc14642f191960b8e46184f9117908be28b822e83170cfc19d818a859f20e411188788543) (ReplayFast.packedGroup 6 0x2ce02582190e1e269c2f6808706ee004c07b904b01123fd40598307041a3b1a0bac04b00ea188c186817511d619c20bac175009601d410c870f134e17b40928941011e188c49f868b002611840bb80bb020203dc0448221140105de009808b02ee040448141778fc60f943ee4175809601d410c870f024a2504043808f0c4624fc345887310f60fbc4364125810e012c53281750335023e043804b1a0e1d7203ac087011e01d443c40a9810e012c1678edb10c501d604381251282023c683804b00ea06943ae409b809617b44264095909a252404187cd07e2226203ac1ff010e04944a0808f00ea060402582970b2e02542f689a70d6e038c2b84095811e20a4168884c811f04944a080750302012c19f833b0d3a1a3404780a9012a142c04d81ef026a29fc10441358306088204dc113010e012c2f68949098a020c0a18173017604d404d817710ca217c430817985360a4c0cf4177857e251c133882a826b0bb417588688137089c13e882a812b012c0c080950152012c19f801502ee04d404d85e902f104d60c08075024a02a409a801502ee2504025868d0d3a021c19e8223053a191c0de80bb028635c411483f7043a1852114c82b103e0f944104223824a2504025833b037a24042cf90a6837b060403a8129005505e62a884d28153376c0254083810602a2047c04b1bb604944a0804b067e088c0478551099a144c288802e811f06d4092894100960cec0bc875d0b2a167c143808f214d05e609289410446021c40d80750302012c00a89010cae21542de83bb02f205f40de89491062050c0c484048447021c40d804b002a17a42f6864710ea21040be861507ee056c10ec1e516990496043804b002a19cc09289750c461c540cd8de5139e37cc0be819d10ea206c420883102b608740eb8b4c833b067434381ef909e0b44415419d90460b44424419b94d221e2092c673010e012c2f081251be237345324125809619cc0438125025e088c6f2819a824b012c2f08597134e04920cdc087143e1ffa092c04b0bc2021c0cc8673024a067401541258bc20cfc19e85970ba218a43398a5f047a3794810896f05a2254440c4075810e012c11981250ce6066c0da89a712ea01d4701812280eb012c339819b010e06d44d38975047a37c40f78a610a1e08a424180748453012c4568223045108f66f880151bca3eca114cc1302b240844244223844608a450487f883df012c6f88087025b04b4015419b810e012c0cd89a714c9066e2cb81c108ae2bdc18b848a824b2504125804b024a06d434e823d03de376c4154125849625041278265033604941424297844e20a2092c265009604940f78828850b021c43c42658b2e07042cd419b810e2504683819b0095093e02588b50d3a22ca125c181046606dc4a0824b08ae021c304804b134e1adc127833f067a07bc1328285103218a42e385d0850b03dc02589511292020c13ec7bf04cf0fcc40f4265846606dc4a0824b08ae021c304804b134e376c35b424f8096250404381ef1bb6206a0f7c24f14c62ce43ae81ef1865093e0e68a1b0eba079430f41b78c12021c0258975036e269c3438a7c8497012c0c080870246060c3048220847f0af442e423d810e21ec09288b484730824110c93520360882119c04b0bda17842f58181002603dc044893520360884117c8b507c6229a110c3ef141d06de043804b12ea269c0da88b2833f175427c860c833b021c0258941033a25d453e89a6833b380c02541998c02180c4ba4185800a2dd2043c0870303012c1bb80131d0105d62f089a68193032444f4157809604de19e871c826b29fc0254131867a281a043c04b067a004c09a8181043205d43878087085604dc0ab8963033e274c7ed87650111021e0c0821902ea1c3c09881350096021c44a842d030619544b1819f036d05d6098804b010e0cf40ba4181826204d40258087067a0cbc0bac6a703022252098c1350096021c098818502ea0cba0c2c1850262021c02581758d4a05d20c2c04b026a061410c870f033a067c0cc81b79c0e0cb20cfc37906ee0dac19f8371050e0bec17f8afd20950676098804b010e067c0ce831d06021954216889e833f0664703419d826204d40258087067a0cb43488181113d04c6025833d0302012c043819d026225020cec08700961a9444c419988d604d40258087030606641bb80130b1e27247ed418380fe060a0cdc75d03fd0616025833d033603d43b2818482eb233c3488174830b11ac09a804b010e06120cdc46b026a021c0258183030b06140ccc6a1126906160438a3d113104d609a804a830717ac0544135826a04e419e8d97041206062f5842d078505d644c88cf0c462422098c67b1b2e226a054c33d085a0f2204ac949005501260558048810f021c0258095015206544e340958d4a0252043c3b100960ddc00986a7010e04e40ab8e451481021e1d8804b002605d46f38131010e0a140244175815206541d88013011600ac02586a7055a04ec4744155832a00540bb833f013617a42698551109a0554414415780961a9c09c842b026e258c07b406780ce1c040cd41319bce1a9c00989d31b5604ec0434119867e0cf44cb84ff0c0a02c42f48dd081cb0fcc3e983e5203622aa058c33f067608bc27640a986f20cfc1b8833b015219cc05880e5023204c4119858b036e)) (q (ReplayFast.packedGroup 6 0x188481e4015809601d4351884d0d1e18140418379067e0cf41b885d10bd20b4441482bd10c602a476d858d03160052056c08300ea012c35182308143012c03a86a30d1e02c427b8083119e0bb4302829b0ce6021c19f833d0676094c2f685d10c3618a4321886301421e8c3d687b50d7a197c04a856f1aea0b3a050c60d0bae256c44c409586320b0409087e112921f3200ac01502f6181403a804b0d46021c12485970159023e0978543052d020e043804b00ea1a8c43c4075810e012c041808f1282025434e887b010e020c0478941009601d4321864910e60cfc19e81b50ba2181c067408f810e020c0258095036a023c4ba887b134e17ac11c408f80961784047409581060a12047c087010606dc43d8673011e012c3288a651be204b2047c08300ea021c025837906d60cfc1b8864b0c9a25040db819910f62bf430981b50e1e2954097408380ea021c025837906ee0dac19f833d06e2020c339819906261c3c57e808f007a10c42f589a70ba225d43148ee9059602840ff408f80ea03b419f837900ea021c041819906e20dac02583130e1e2bf40928673002a023c04a80b314d625d43118dd9205902ce02580151be229b40bd894920261e5204ac08f067e0de403a8087010606641b8836b00960c4c3878afd0ce60cf41018095033a254c2f086510ba225bc314811e811f0cfc1bc8075010e020c0cc837106d6012c189870f15fa0494339808f012a02844ba80b3047607bc4a98f190d0e2172059c04b139e021c47e40a1867e0de403a8087010606641b8836b00960c54189870f15fa049419e85e10ca217444b78629057a29740594095a04229aa047c33f06f201d4043808303320dc41b5804b06261c3c57e81250ce600540478967134e29bc4ba408f81060c4c38782350249020e03a804b067e0cf44a086490c86020c0d285d1011e10b43008607012a0284169884707d2213a050c7e307d21f7204ac84905a61f7a047c941011e18043038221045e24d2047c08f012a181c83a4095809601d43218649067e0cf40d285d0811f020c03a804b0c920cf4009842d1495020e02580750c86192419f833d04a61744303827b0c024074141837706d625246f5407580960dac03a803d0106094c2f68949134e04a2041c04b06d601d401f80870106025443f86030136023c05081f50aae066c4a0875d0cca09fc2cb81bb059d0286043808300960dac03a803d012a21fc04d887b0c4604d2047c33d06760f64043808306d601d4025803d012a21fc31180a1011e21ca050c0870106012c1b5807513ea00fa04dc6230bc2194a04ac65b010e020c43980a110de02541f4887a812b021c025836b00ea00fc4878878811f012c04388e50129020e025836b00ea00fc01e80831092026c4a0808f0176243c45a8123026b239411c41238106012c0bc8848817708fc04d8941011e012c0438629017634fa04dc04b06d601d401f86731bca22ca041c04b06d601d401f80830ce619fc3438de5119e40a446540838096250404780830c461a3432b809b01760af4025836b00ea00f44a0808f0c462394345823910c902ee025868d010e0c1c64240838096020c0944089831206ea041c941011e0224041408f80960dac03a803f0aae06940474089809618a4122804b06d601d401f803d121e022409a89fa8113012c31481748107012c1b58075007a0dc432b85e10106213c15e826f10c9020e02585e106d601d409a803c80eb01d40258083011202ec2f08143024625020a1c195010e012c3398975139e379412040bb8112020c0da80750096269c09180bb010e25043088974824716945144089810606d403a808700960cec04489a7046a1ffc53089410b4a429a044c08300ea021c025833f002a0cec2f485e10bda022443a87ff108208ec285881b02fa21dc0ad89a30016169405dc5a10ca9022602585ed0bc217ac05d8089108a0fbc4274089824605dc015808300ea012c2f685eb002602242d981b5010e03dc74781a71c3a050a0bbc08300ea0dc484f82d30fa9048e05d804b0bc217ac04180750246203c1f788028247012c2f685e10bd608ec11081ee823f0b4440c40bb810e012c43981a102ee048c08f87df0176252442e8849010e0af44394177810601d40258177109202cc2f585e114cd02ce0438873036a012c19f833d134e22e417680b30ba205e6314823e82ef020c0da8075010e012c2f689a702ee168c2d089410f2a25d20bbc083009617b4043887300ea19540da89a711720bb410c833f067619cc2ce85a50d3a133427688b5115a05e445740b390e6086419f86050c02066445788b512820a6c2d185a50632133438988ad0f4e067a04ac86f07c621b2041c08710f201d405982190e1e04944a08087011e012c69f8629010602540bac0a114fe216c1f18858812b01d405982190e1e04944a08087011e012c69f862901061adc2f082c1057a02543f04129814229fc10f40838096086438781251282021c35b85e110e6217415e884905821f7c4a480830142087a059c04b00ea086438781251282023c311893f016605d444c40b3809601d410c870f134e17b40928941011e188c49f837706e2004c52480b308ca04a407b901b011104a61bb837108ca021c80d81428167292403a82190e1e04944a0804b010e341c0478623127e02cc0a18f190251) (ReplayFast.packedGroup 6 0x562448c66800f03b400380090261001e00380ed002a002404a801302ae05541bf840f0a0105560aa8051177630b40eb90b482ab07042e3815482af055c02887bb1775055e0ab838900a230d429781590e4e1ce43c3815b0c9e13648518ef90aee15d4102844300860434617415b80260dfc2648ea5006a167c76783750e81056638d8fe9076201ba0abc01d0672014461a8c2d036624da00ac00701da00545a341379f2a3a0200ac0ed002a04da0a2c1cb040e14bc7694137963e444409b401580120052024c1ab05ce0124015401581da286c0e08b39028a00545a4854b1dc60d6a00ac38902ae1bdc378873f0f0e438c00a837f1d563a947468b4b1686192c1aa807f0e85055e8878360828b03b450d81c1028a2d240aac39d1c5a44820a2cb4107120ce42978145026f1ccc5a1401589b22d12003c00901da04c400a80ed000e04dc0288bbb03d2138a09bc0511825001e0e08b3914362d1c59b81dd000e05540388149026d055659c8007166e2c7c12e81dd169204b45a288fb0c96167c0fc856512d6131c13640718026164c1bf850102c207e47ca4007966e2c7c12e802303ba0e2407b890316820ef476587210e321c7c37087250da6369c03884b7001a001c4a18f511b3e05741a78b450956065426b859f0a4609ac1e28912802b002400a4143896a07a4146413580a2055461640cf876a3eec806401581da07e406784bb00260dfc207874101d63c9439984a706ea3c7421a82bb0ad215ac00a849c819f03b40fc8135028603b40e880cf026104de028813682632cec0288c26819f03b4399849902aa01440988b43019e0e741e880451e8225fa0aac49f167104c61c4805102622d220a1cb4100a230b209bcf51168904d66098051166d04be2008fca824b0ef420f40ed8012350407681251872048c12c412581da0ce41c48733024600146218c3d187e14ac0ec84011d35048e0098ed70706140405e803c82331004237842081db03b429d8005216630e46228d41187a14a419c8733028a30fa083c2050d5903b609290b3070636e401f81c701da30a46288c39182e14bc103833702921cd40918d41189503b61c1803d019a041c0768c27004635041c18c2d0e66030c6178f6908020462083cd41020e0e0c01f81c7025e04c625486f70a5e0ce43998131187a1cac61f413189521bdc39f8207068217f41d1839f14ea11bc53d412f870631146328023007a03343998f6918da12945e541079b72041c0978d41183504be2978339028a419a096c0230ddd04a61da84811f81049612c8c42824710043998c4c8243167c767411f875a3fca058c0130a620e0c2808593073a096c058816109c2173c76785050f3904662a68bba820f308c6dc8c7681db30cc6dc8c1281cb14c42d0839d03d623b427080b0819f23dc5a040c983a208b2056c0ad092502ee0a481d50a560bbc88e40b381c2363a058c0130a620e741bf878b1dbd02b61ce85930a620b9c10881f3035a163412186230d221c52054c6d121f502861bd841880e70014666406d80da332c1dc8be680db0ed41db8be0800701cc001806c80df0dfc0374095812a028402880051875028604a8005184d0256027804d01270964664408f84b22cea044c019200d021e76a8397040a1be41ab408380462c8203ac2791cdd019e24684831945012e2648200802b42242cf84148027004c03a8015009629646fe802c802b020c043888d0106019c00a89410cfa0224072889e8113020c0438013036a005403a804b134e252c44083e51105021e03a8013002a012c19d835b20261dd480d80671282021c044808f049a19f43f182c105ae21944ee8a76811f01d4009801500960cec1ad90130eea019c4a0808f0cfa0392047ca790fc50226009821300e9021e03a8013002a012c19d835b20261dd40338941113619f40644067810e004c03a809310f6012c0449013203621bc1f2806681131a24043886a80cf04dc4364013810e21e402580670112232c04784f7002a25040438013067619f446789a704e609fc387818f043204bc14b89a905e1023e27b833f067616ec2f481870231022603384f7002a01d40258dfd020e00b2033c08710f201d400a894100ce232c33e88cf010622644dc82808107055c03a40678106213400a8075010e012c1448dfd11321f3404488bd11160f2c097880d02b2019a044c04b00ea37f43e68015051222642f0860101062134043833f067a375c097880d0e1e019c2e8815302aa157420a4083802a250403a80870096094c2f689a710f2233c33e85a71195005602580750d461a7c00a80890bda02c4047808301420a6c33980a905da02b418c8095016502c626b833f09ee2654178817309a102b638987a70106028414d804b00ea1a8c339860d0bae04c2047c0890106012c03a86a3010e023a054c07500961a3c35188ce811301d4025868f0d46233c02580750d4602a4043812f04320dc41bc868f002a135c2c38089059d02a605480b1015902ce11b88628163020c17680a1053601d402586a30ce60cec431823706321c4c3d3817113c102b603a804b0d462132054c08300ea012c35182bd1099028603a804b0d3e1a8c465401580ea012c34f86a31196020c03a804b0d1e1a8c339833f0676230c46780b105da13dc050884d13c21e8c3da80ad002a095413f886309ea)))) (q (q (q (ReplayFast.packedGroup 6 0x38d424b401381a602fc298855902de05a40098f110056062c04b80c1013e057484980b6817f06bc153802a813b051c31682b909e22f12014c09d017e00a488440bf81a6165475c805b013a02f42ca853101c502f648180f7017a1d1c03ac07514e102f61e28238813b0e54298859511da034c08b85310b2a0e5404e80d3005606bc4768eb9017a1a440628328817b068c0d78395008a3b540b88f2b075e12641ab858513ad02761ca85310b2a23b406989f10aca00ac016811701a6058c0ac820f034606bc2ca83950a6202f405f809d112e1a5c062c2fd0b190276298859511da034c35a866712ca027402240bf8d721ac43338896817b0e54298859511da0e6424c81990cca093a04fc5310ab2004c05f8e4680ff06d40a6853102fe17d42ac8ee11c8d016e069808100b501f600e90b880b701fc02d807d0f52034c130807a80fb01f403fc3951ec901f6069910100b606d404f805d045a411411e807f00fa00ac0ac896504aa256c2f582bb2016412a03ec05b036a034c2989101013e017482280bd1c8e1564899817e80f706d41ca8ed51c5a15fc843405b872a14c412d80d300b6031403d807d02ca00aa071c39511da045a062c0c501c6016a08bc20f21fd0316069805b072a14c4476805d045a083c822823d022e083c02e83950a6223b40a6895b028e031208bc05b041e0e5429888ed01a60174822822d047a01fc08b4193814623b466e82b9028d031666e904b0bd608c202dc05d01a6082c12983950a6223b402d80a304c60534062416582ca005a02dc0d30416094c13083950a6223b4122801100b60a3c797896509d6064a122c0d30416098412983950a6223b4822870b0489082e105853104cb0e5412dc0a3099d082e06983950a6223b404fc25b034606bc366809f0415096e89f817b0022052c04285391e2d02ae18f8b8706023df2051c30d0612163204fc05b013e02ac84c80a281c303845c780df1651038607080db17fd031677080c484ab42f4051424f872a161c1a88468848b4114147809f223508fe11e807f005504de09b8564847b3f747fa8e54846f017421c808a802b2f6400a41479e3240ac15d41318a6216543d08e688247037c11f40d79dc23c42069c123046e034c11e804d04aa034c11e824f1c2204c40048ce718fe035c67140d382622d4c0048b65039204c4127823d04aa2d4c7088b93171e034c594822d028e00247a88b6481a7034c1224255847a0954026813104af0024664425582622dd211ec131047a405460c423d849e3844098825504ae08f40ef90152162316212bc131202a30ea12ac009202a30aa127c131000e002466b8b83202a01346244131824604c41278051202a4392127c009169a002480a8f628263048c098424d80a609260048b6082631ccc12681310492093c0298e11202a0024327424f80463b346da873b00a6013c00490e916d109261248130826b014c09a424d82620024029824b809e2d82124c00700a6002409ac04f16c504c611b9015001204c40768e110012092c09a824884972d14028864e84930b1c59c4245896a029c12e866883df0cbc24e81ee845f00d4671854719c9067e25a8ffb1229001e0cf8db9073a40540038349001205c42e3912a81af074c06b822e833f00241a4800706b6067a121c1d7011109060eb8982847f0ef43a940a988ea037c20083b71f95015612e815f00aa02a436240c98e421b84064423d858e2e4a117c4b5051901262b081610e29001e003822f136601247c5422f800e06c42c984c91f1a095c6dc822f073a38b477180471d560114396870b055a0f1448180f704771d1c11cc06d123d08be00382570362164c2648f8d21fd03fe0e684e2800f00240918593069214c41ce90150e6638b447680451eca042411b81a701fe001c029804f16c22d9c5918f5716d103fe71685930a620e744768f65008a04240d382370e66405407f8c2b18fe33245b28ce317ca33940e98e1b1b523ada07fce2d0b2614c41ce88ed1eca011408481a7202a03fc11b8733202a08e459f8b91121a08ba11cc733009a073462b8c5503c22f0211bc37f081e05e207fcc3b009a2dd2072c05301d9020605787b301c6104c07f8080815b039405642358cc61ac20d3c171034d01c6771807084671324646423186da158a117c123165108b602e80168453072c6644227800a333a111c3c11e59088671c896d1e49087e29885950b0d08768268b2c843714bc7cd4111892a167c09081f506ea0442109c59f1fc508460d18e1c841b3c145bc4209861a133a100d04907b2102c217414589b205120ffccf31b7232020fac64b0b8a1df20f7c1bb123107ae0748bee8383052c8814071873a14c42c980e511da01c20dece39164502c6298859301620e7447641bb86220c5401a41b784ee063a0d9c4090736056a0d6c661112d06ae0048c7a834f38ec27741a5801233420d0c00d0435067e1b38fb681db0024003c0ed000e2cf40288c288027004c496419d802645320cdc0131d4d06660098730831f004c374418b802614f20c3c0131f7d060e009874a8303004c82a4179802614020bbc01319f505d60098ef082e3004c7124161802618920aec0131b35056e009837c82b3004c6b740178026005a0abc52b223a39046bf41558cca1262003c00702aa002429d809482ab03b4003853b011d) (ReplayFast.packedGroup 6 0x41340a08b22813311ec055403780e2026404f8037001241343c68bce806f004c038865d08f619cc0518f49027600dc0e3812508f60e4c32e89c1017a0b0416982db1356269450886290442407205ec01d1c1a00e201bc37f08a228144c289c1006e0b64497842b142102ae33980bc814701c432e8673002607cc0eb80a31309026600980710cba19cc055837f0356026406181258cde40c47ef40c381861e345f040c381b6039c497409983e6114404c40ab802619cc038865d08f600240558cca8147262c8188246813f01c423d865d0ce6004c24b80c3140a0c3c6f48fb10f0101c6009809f0146347c0928cab00e23f345cb407183ba0c4c0098071158e008c06d825d05ca0adc8764125813e028c0098d1f1b722e5c0f180710f1a301c0098db901fe2e5a058c0dd1c3636a409240a3813e004c18280a300a204dc0988e330046067c02882190ce6291c5d78133016104c60098fcd026104de7e68b7e814704dc051414181e239fc0578211027904ee330832a826f014409b8fcd16b904de6dc9111166639fc0d1811706e63b72051cc971b72028a098c38b00a2008c0678ba0814701445bf409f8026027c0048cea813f19cc009809f0146047c011819f0012340c0988e3316dd04c6565870f026204ce73f80f1015e06e43bd8043170e04f2098c1d309c62fba051c013023e002464481310026075c2718bef1cfe392c0d181b120c60d6a04fc0130146047c0048cf5013e3f345b740a38026047c0048cf51912028c098cdb916dd047e0048cd281a7263c4c5898c815b14bc05684a8818b2f3c31d852f077a1d32061ca05131626da05ec497140902c68888b32815b1e442bc40ab8c76125c5018de91409028e00e8e5280e301c46a6409f83d2151a04dc8db12560fcc48f409983ae261203dc92b0cf624ba038c5471aa90126296892a802b0da420640138e66001e04f8013000e18ac2c98531073a23b406980ad0986132400a825100f6012432386410d4e1a842e880990652396c15582a302fe15840bc83a707521e62024c09f01a6004c003862b015a132403d85930a620e7400a825111da01c47f180990652225c1578499009204c204cc531013e164c03d8013000e18ac1ce80bd002901ee04f8593002a034c00980070c5602b40624015813e004c003862b0b2614c41ce88ed00e2034c264807b0362005404d80499f26011a00ac09f0026001c31585930a620e74476807101a600540718499043e02c435b401580f6027c00980070c56164c298839d11da01c406980ad026607dc26481b101c60054060849b01863df410a80ab037625cc2b0804902c205ec757823d01ee240c0f7407b81a6027c1ce85310026001c315859311da01c40998fe301461e8480a807b0c1e026414740a381a6027c2c98fe30a620e7447681330026001c31584c9014606c401580990412011c14782b51f25028e069809f0b26004c003862b015a07dc08f83b30145047e04f8593073a1e742988013000e18ac47680b18a1a152a038c0b100e1045e0048270820307540ab40e382e243fa06bc56f09e5031e0f08bfa818b0e7429888ed21fe0cba061c2091f49027e00380130c56027a060c0ed189102fe8368f36817b23b41928f008133011404c819b02c600aa018c35b12c21e5c018409f81a636e404f8013000e02f45178ab900a22bc205ec35b0a9502ae0e581d716c502761d5809c814734f45c680510069027e06980131e6902760c383e0802738440f88012812f11d4666407fa08610da00ac01500fe025c5e68c56802b00540a88c5e812f11fc2388c5480ff1244244847b18c1016e68b84711a3100a62378baa802f030c23e8ff88027034c6dc80d3029a004c265805b072a004c06984cb00523ae4298809d1bba094403f8f490656025c09d84cb01460e548618177002e3fda04bc0d3072a430c003802b02ce025c0ce8964813b027c04e40a3927a2534015409f872a430c08b80d2813b00a406980131d72240c07b809d013e06bc0b38182813f0f1411d409d81ee034c003802b012e059c1ca90c3099605342988ee10139005e0b5855f0aba08d41ca90c3041e005c08f8f10812f0c14381402980520e5486180d31d72025c2ca8117065d025e1ca853104a2038c03fc3291cb64252014c0d3002600a40b9816d030200aa014c0d30026132c0a6802900b7154c02d402981a6004c01480971fee132c0a68531072a430c116805d041e059c0c9823e8053034c009807f0aaa23c4014407f81a6004c1ca807f012e027c2ad81611bc1027e06990c5046d025e0b5822c80ff034c00984cb029a247449e80af00f6156c02d407b8d720554359405b872a430c10780d68027025c0698013017e00a2009c0d30026025c0bf81af00530e540228f6500f5004e04b85570ab206d41ca90c301a600a402d814d00263c44770807f078a40ec2fa407f872a430c01583c50f2e01fa04bc3952186034c02d8097022e03da04bc05b01a6025c2b2809f017e407204fc09701a605f40088136812f0e5486180d300b63ae42988097017e05bc80e82690056158c2dc85b506da051c05e80c7014604040bb8d710b91025e04b80d302c60e548618531033a083c1328964813b06bc0ce8965013a028c0634097872a430c069802900b63ae4298802b02f624140a580bd1e9205dc05180ab0282)) (q (ReplayFast.packedGroup 6 0x1dec272405f86b24404082404b80f6012c00c807b000e014401a808500da015404b8ccb1fde33345f0840101ba3f2a02ac06d003a0d0c6da873b00aa33f43b98cee80ab03f400e806d06860e2c38f8da70e320cdc1e287a900860d6c80189c31246100482b80dd0e122fbc1a58be280970dfc0228103006900be057802e808b014400c402f883a1014256401980f6001c00c81590069006603d802f008a012c05f87291a421254325805f17e6006456d872906fe323403884ab021610bc1d88054817f01ec025816301fe302202fc4c902223aaa025c0af1c9600ac078805f02e20d6428c83d91c562c2c3bd813d2236198471d4045808a34642018d46808b00bc03d80450096345a04dc0af1c963aac1ac8c8d1a1a0ce414a404b81fa10747288bf303c2071c0ef82331d850116017807b000e01146af8e211a9e0e4c20080fd083a3944604809b06d203740e38526808b001c07e841d197a39443d48043078a0da41b98205008a132475581b100963d2400a80611f1a191c80e8905017d01162018bff1946392439086f703be431a017c07b000e00bc6ab8d19003a011468c8d47010a0ed460083c5216a27140ef835b15223292017c07b005e0dfc0638d21020712540ae40c780f60074022408d892a02bc725802b01e20d6c1af8e2b027e0e5c09584a306ad0116728840f01ce0e5c1af8044805f01ec0178164810b02bc725802b02e20d6c88083971daa1ea47b281890206130471488ef1fe2023404284d51ae60d5a017c0fd083a1ea41ad8167005a00bc0d181e30262035c063416781fa0d9c0214165800e357c6aa816502c635320b2cd1f003a10041da846d1f82037407e841d180d05666758ce502b2058c671415982b233220b1c49502c30dfc0aec64b0a8105661da8fe90a4a1c620a0ccf517de153c67e409d96662ea42b38ba0808b2c245858d571a4234f40038d5f1ab613640968cad024a3d24853819511ea068c35d8a0b1c3a12ac49c80451d86113c0ac8163013a27da050c64b06fe2604050828c816718cc0e39072811f078c03e407b80f6023c317407b8166023c03d80051a82332a03dc141011e01ec20b8401093200146648097071640344588fc682833f34059c08f006a01ec002814102ae02ca0a0c09516c102ce6648b610716332c200846f1f8a02ca047c141000a023c32c8d1d1c66400208dc05116f9023e0a08d41023600140a0805300a2023c5c08157892a039c20780fd1ca2430402183691db6150208dc1411a82001403d81411a42046c04a8b7482372b6c719849516ea055c54880e31a1a046c68f852902ba06c47558e7f00c22fcc1e880db01ce24920aeca911a1a0ce456d80e31a3e3d2456b8d1b214e13640d188f51c3a27fc0218939040a11047bc4157892a05466468e3316ea039c3c680fd06ba05445f9415588ea27320a8c1df0406036c6fa8444828305040028d1d028f014c0288c431f9a2df20a0c141028e00140a88fcd00a630f20a8c14700f610041c585830e7238147b3836321f9051e0a0807b000a345c0a3815118760794295875482a3100456d8a9101c6343408d8d1f06721e0a0a3cc8d1f9a051c0a8910b1a19054668b8c3b08020ce41c783d10a560a543ac8ed91a3d051e68b8c3b08e6323468d8333096612644fe40a3840a028a0a0c147028201ec002805116ee2dcc0a6c3391f91051e002814100f62dd468b8d0d03ce100404a8147191a006c49d8ee4828f34340f38adb01c6347c20d86c11c362fcc05791531c9505060a0805100a63f840474141800a2dd47f0809481170e5c83181151ec24112042cdf5010a022a09bc3df04f2097a063cb83018e34d2099c3d111e627e41f989de826335240f08c0281a7198446b40c58b8e437a051c52b09cd0216506808480ab036c02a409b83c2302203dc07300f63f3404d407b80f601440028b788137026c0394069834201a204dc00500f6014c61f407b800a3462038c1f90ac9018e027805316d101266a08b6e802319cc009801100e2018c0048ce501ce3f343c690ed172230047a6831301b6246c17d832b055e0ab403d80490136109c494406380e200440098fcd0f1a018c5bc821d1751018e038878d0026018c0088051199a028c67e406386fe018a051d04d17d101c600880711a32351c7e68241172101c67e680110026028c0388b9b17523aec2198b2c80e30044051807100120312038c05100e2002472883731d763b745f440c580a233ba051cfcd16f2014405140c38012320a051c009199901c6009800919f9004603880110cba19cc00983130432081c0699031014502f664680ab840e02b2051c9c1137608641038fe7131d027e1c9852f040e02aa01bc0371a1a02662978207095e1dda01bc3970cba028a008c0370132002404f8009006e004c33980710cba02646648fe1003a0cdc00840ab8e2e3a0a051c52f087900461c9852f03ae039c1ae80fd0f1a43b4008809d17ca3d3406d8039124e23fc22586c0813f38cc5b24099806e02640048fcd16c9026601b80990ce600240eb822e8133095c01bc03700e2197448a873f0f1e0e4c10d403780e219cc0098037013e0024092865d1c66054c0fc81d1130900de038847b006e02640d5833700122d34719828b018a320204cc03700e20c1432e8673002636e40048a2316c23d2409d81250132) (ReplayFast.packedGroup 6 0x3c140a88d18806f2eac8888b348053392460340119c923022003cfcd0022001c014805116ed00a67f08007002200040148051041a2dcc20080370026167c5bf8099170100de19c820d080211bc00080f3202a238c5bf4029800e00440008037005208345bf8b73016a2dea01bc013073a0e1407980470af6056c1ff8051145608345b98b7b01c60e2c19c83a51ee1001e7828011000a004c0038037003201445959111173500de00280130022001c0008037005a167c0288b2b174241345d14037800a004c7828011000e28b40288b9b006e2e82003cfe1000d00661cb8f651daa39b473f40079e0a0014009801100520004003802d0b3e049400c805b00ce125c1e29111076a397c59a406797563aec596405b9752159c59940079e0a001400980110052237c1ad8e4b000e257c01bd111165e02d4593400791be001c5d4402980a2004200cc487005100467e680110032345c5ba8f0500b634642008067002600dc68f4067800219cc00d802d17e634740f380790109006600080110ce6006c19b80051e0a004c00c8b8f17222e5c200809e803300b43398f05002604940da805f092e38841e2808113d200646c381b10a36253c4f282250cea25ec2ab89e680331d840e680191a8e42d4600402d815e404a00cc0191a9a328c012c65d015500660e68471080202c400c8c06803716bc00985ac802300040da801b1a42345c5ba80110b3e166468e8d1f03ce3c1402f8d190ec210040f0809b17e5004600d8b751a2e346c7828d190022004c68f8025152234341ad802d214d009600880131e0a346464681df03c200945f940119a362b6c00085a91a3a038c008401b8002006c002859f1a9e100c5cc401b800a3c14009801b171e2e4c5c88b9708da0e4c200803116a6008c0cb84b5205e04b435d87191706135c3ab83970f523e641ab40319e0a2e445c98a9106b6429c5c1802d805a068c06b401b839a006c548835b1c960204033401b800a004c018808119be3fa439086f7040e12a400d90c680cf038403e4031800a004c012ce4b1cfe0d6c76a818920c5006e85a8bd2802332342598197003603ea000c02500023c1400840278c06038c09240258002009412c8e330ce63c1471084970ce6170c32a8a02804b0234317808d0b2e0004339802504b22adc0138f051d56038c02f807300c2334c0928cc707a2053a013c0010ce6333c3058a91006100960338001011a165c12c8c7b1e0a01cc048805f198e245439c873f0e6e1bc43c787250eae3bcc0128027012614a402bc057020e3a0a049cab7156a2ac42cb8cd31e060a4405d40918716123463d81c3199d02360468067000a046a018c35b00622762046c067000209642df808d1d2240545bf408d80a2019e0338092810b037431b8e1b01961b1c1b2842280cf021471980671a9634740468c05077a000433986550626037c31d83c5090624844f38139136102366dd836d015e38cc0008d4b0ce61954189863b0119019e0428e330002019c68b8091078a01e404e4091810a38cc0338d17000218dc6dd80af06da0242033c001010a38cc03383c50102027633986550c7227aa040c0791221019e04280ef0076071c0008e330c72152404086390ce619540338711140502463398655062602364df84ad05ba0472042c085000a3472042c433030a000412c8bf30122405468f40838f762f9203cc3b7076a2fca000cf05000101161da807c800301ec7e88000805f2fa45f78beb016a2f8a00ccc0117e62f4c1c983370529001e59980a91741000603d8007003200bc00080350b2e2d945b78a2300f201145b3407996d2165c02f803380962d8a000c02f003201ec019830500020dfc03c8b8116f21254325847500be2dcc1e8820113dd01e61828079175628ec0224079860a1e348888a17008a2cd2000c01900f6001c0198305005e00045bf8b7916ee017c5b9804b86960282000c01900f6001c01988df005e00045cd80cf0042008c5968b57015e3aaa000c337003201ec0038033060a00bc000805f013a44445958b27069601e2000c8df060a02bc02f8e4b00563aac09b852108ea0e7c39b8725009600040118ef316a1012e23a839f0e721c6c0678343170a0ec40994033805e006403d8a31173228cc019804581ce1df2019cb75066e001c5cb8b91171e1004236803302462ca2019cb91072602bc755829516a500be00c807b000e00bc0228b7b16f22dfc05a8032808b00bc00c807b000e01141bf804b02062eaa025c04b176e2ec474680b50e722e3438d8a91205e2d7a025c495011a44447468155165e1ce41ad871b152240bc590404591be01145d58b9b010a257a022c8df008a392c042835b17462a44067802316bd01161ed83c522222714595835b019e2a44041402f803201ec0038b9902c62dd45c78085076a0f1464e89c4803301ec0038019060a012c02f8761008a00d40178ccd19a6331c1a580a102c6332a050c33900f100be182802f092a07d406681d7014100be0178cef09020ed46f7871f1b4e03f4728841d17d2037485a80b3084900be00e830500be00bc66c84010252037407e841d17c500be23a801d07a200bc036814106861bec1a58723014a031c3658eab1902057c5f3402f860a02bc725802b1d5614640d4802f0696031c56080be818f0cdc200872f1bdd00be565802e817f))) (q (q (ReplayFast.packedGroup 6 0x4c005802300120004681805318e5008e00580230012013c00080170026014461a40238016008c013802d00a6003e0048001002e004c54380ed001e2d22016c009002e004c01b8b6f19ea00a61c1803d0e6633f47ab81ea804f002c01380530012000400b80131a822d22013c0090046002c00b801316de0d3407a8c89004e2fbc25a80c88047002c00b80130012000402d400b8016014c0058219000203b400b80130059003e1c1802f0079002e023804f002e002c6dc800b008e00240188029066e005c0098b6700821dcc59187371e76003c5b4400b808e0024018848f0052005c02b8733070600f40668055001633c467c80231eed015600b853b21461ce43a7871b205e07fc82b80c28063011c02a804f0061015602c8066806300a4023800916d6288c24790a30e721c6c7248b2300ce00240238113060a00c402a835b016a437c1cd806280cf011c6a0804f00af00a4004804716d615145a640298012011c02b8ccb0ee61ce439b874f0de200a40d5824b00b336e400b4029891e044c1258ccb002e1ccc1c1803f007a333424c81c70022033408c8f3b0052016202bc009008e35041254047802e004c004800101da00b61cb8733008e3d940164031802e0c140098031011500de00b8013000230d2013cc89205e340a00bc259002e051c00b81a480330e5c0624017802e00240008094802f006400b8411004e005c00c84110e6600240398067000a331c0a68060802f0024000801900f2015c39980090002006401b801700e601ec12c8ccb22161004663833900fe334c7db8a51014501fe8858cc706721004471405780ae00244ea407b84b206aa033cd4100af09640218b3b0012015a021c0090001006612c8018804f086400080e480331ccc00c80670432000402980ed187e0e5c76a87a91d1a03e439c873f1c0a1e3c6a08c3d004e0f340438357188a15fc03d86730085019e00c82190002014c59d40198e66019c1248d410012000400b8ccd184e00dc6658499073e100439f87370f1e1d5c76a87a9072e03e42e683cd010e0d5c669857f0031019e399800906b61c3c0338ccd156e331c05a854b19a50186000806101d901e60298069a21603b2033c00101da014c667406180a6332a02fc0a700d1016e622805319a5015e02982a080ab000409a80ec808730f436e8c46804f009c2c1403188120dfc1cd815b0a6644043d48115044600c41ab4037871601ca01ac25d11b900c620483d508b605d4326842e805f0e5c3d48ed520c63d9408480b9036d00b608783972202085c13b819106ae37d40c740279bf2009a014c2c310e1009e1c5846f08a500664588f6c802306b4069802a801f0434007822d03824242003c46f025d00060088fd1000e009c6648f050022004c6698ccd000206d45b080970032017c2cf8cc7006a0d2c77b873f0f1e01e200cc007004e332478280970022004c6698ccd199e02d48518cc70e722a4400c86c318f6057c5f0402780223f447f080270022004c0038001005200b42cf8035005e2dbc8268b22805f001c00080110b3e00d40168f0519b6004c246839f0e721cfc39b86c30f1e1d5c1218be917c62fbc1a580568053009c00880131e0a001c0148b6b16d22dbc05a8b628053004400980271e0a001c1ad8e4b005e000400d805506fe192c24a8029214e068c08b837303ae2602014c0db1e0a444467c81431905009e0038b651fc2001c0008027005a020a013c00719ae00440098ceb1e0a33941ad8ce71c963c2c5f291050e4d00460138fcd0021009e003825919a200040da8a911daa017c63d82050202089a008c259000e33445b081db19923c1403980011d1a1ce43618089011a2f82003c0071c6600440148a91006228ac5b980e300862a447198b73041a0f447828eab00c228ac0718b7f1e92055c01380371701010e5bf8b75071205145bd403180a200a40088adb01c6347c5488d0d1e0a346401883d11d5601847a4800702ae009c690803782760c4c32e89b4806301440088a91214e068c0008f0500522b6c68c8d0d1a36038c68f835b01ae405a014c0071c6600040148f05000a004c0188085005a167c01b4031800a004c0088a911e0a00a40038e3300022e445c18b9700623aac016859f014a2ca45cc83b907a214bc1038e8308ee0fe43c44031800e38cc002801300522e5c01880108053001c002837f002200a475581b10992103c07390ed01fa0d7402189051db601fa014c007002200141bf80131522000400d90a7092a192c0d1811703c60dcc4c040119fc2001c71980010122004401489a116ea2d3c5b983390712083480a8b7f040e02b432e8b810b3e12540fe8295089a10fc07e89328053014400080111e0a02446868d19071e00a4009859f1a3e348432e80bc8053000402d90150b55004604880071c6600040088f05000a00b4009859f0ec200a401bc03700ce14bc103821d1d0641f448a406780ce2cca014cb5317222e5c0128b9880230244028800500263c14000859f0ec200b40e68011195a32ac6528bd30cba392482e821a8023052478287610052024c00884a91ac63002049c089180d00a636486c50dee36d46cc80288023081c25486f3015a36d432e80108123001c0008157003502360579016810b001c000801b092a058400240799c863a0a033d1111751016e003849504b2) (ReplayFast.packedGroup 6 0x7a007c003018100160e680828003010c001800b00020ec412c8013010a0e44008807b08ae00141bf80f50446020c0d981cd003a3fa4030872107a21bdc03b8eb48013002400740118012011a006c37f0131001e6a080068007000c08980230052009400681130022002a006c01b00120032008c015003600041d8801700a600840098087004e14bc10380a700210056013801b00020ec4089800b002a006406a808e802b044c000800b00ca006c0b883b10012003400b8015045a017471c853921ed00ae8808032804f006c00480270226002c06a80010762003403e402984b2002a012cd41001200b2011c113003f002c00382588037044c1a6800a801b075c0e580268007044c00680050026000a006cd41001200040a9811303a200341e083bf001605c412c837f00360c4400f80191dea06cc0318023019a026c71c83971e8200dc1e8809703f225c2011c1130002002c12c837f077e0f040b880191dea008c1cb809a8047044c000800b04b20dfc1df83c102e2006477a81b300c60024032803720920f4400a81f91215007e089800b009a006e00481d100020ec4013801781aa01f2006c1530002257400481d10762044c0fc800d01aa01f4005400384b2000a006c1d10226014c013825d006a0c4403a89688017003400280171a82002a00bc0570012013403c400d800600c4006802f0015003600480130129000e001800900f1000e0018055005608640a980e900763ef40fd400380ae00041d880a704ba03440ee831100061b5437b870d05d20134005800d0c7e00f2006c09d0952012a000c009001a004c12c8079002e000200ac0eb00a50006000802a801b00240068017004e01e400e8259001e00140eb80d500721b146da806f1c92013a006c00d0012000404a8005001a0734004800100de013402b84e300a1003600b800b04b2021c00480010106001400a8023001a007c00d806f00a60cbc1dc89ae801b081c297835500c611e4325837f081e01bc21b8053019a008405383b9001a072c188806b068e1bf43a283fd045500560048017004a00a404382070a5e002c12c800101060014264803f0c960d542cf821302420dbc0318015038e033423c831100de014c01080a7077201ac36b8f27024d00fe0048017010e081c00582590002020c002801f00de014c19780a70772239c4c389f3021e024410b4025800a005c0438081002e07240a4800b09521bcc36f8d9500461b4412c8393004a01fc325859f02a6005c005825900120004041806f00a601c4255805e802f3504002802f0012004c7db8259040a016c018911d1b5e1de40fd803f0702076400b402f869a00bc01ecd41002d00be004834d00f2000402b8db900b6073c295802e805b0114016401f804e0c5c03f4011801a0d0a003c013000b0024000801f00920c0c020806d002e0f14002800707061ccc01f803d0932019c00883111359012618181ed0141007e000801e805700ac02b4045809a00a2015c04d0015007e00f802b000a016c045804b0a5200be3aa873300b100ae0028056803f011400f8073004e011c034838301b21ccc01e802f00921d84200852f012601e200fc045003e1214188802b01120e0c01f8733007a004424c83c5135a001c04640898622036407b8053076e029c1e288d900ea245a015c1ed008a002c0228087003e036419b83b50a5e00ac01b83911f120206399806280573b54831818d0459007e0228083010a022402883b701be36e4015801f0e660184236852f040e05240408e7300ad022602281ed0105011604f8045009a015a022c1e301120112050c005002d01ae36786f11eb201aa04fc24100f10276009805a8137103c0ad4099881e056c111806e812f103c02e84a71cd5019e23c848500cd024e19b8f471ce1024613a80b6811b0edc02a40818e421c7c37b8da7037e07141668424806b029c01a400d81a20ee4390871f0dee1b4c78a8003001a06fc16281c4800f001c040408b800e08a2044c0072199021e0038b96810b001c62e4083800e2cfa03fc007173101ee0038a7280f3001c6644073800e33aa036c00719c501a60038abc80cf001c6a34063800e2e42030c00718ad016e0038d1c80b3001c68c4057800e30ea02ac00717e5014e0038b2880a3001c5e0404f800e2f92025c0071a3d01260038ce4808f001c6154041800e315201bc007170500ce0038af08063001c646402d800e31fa015c007183100a60038b52804f001c5b24023800e2e4a00cc0071465005e0038d16801f001c0008c2a80172dd4003c00b001e014c004800f0046001c00b801319ea00640148b6e801f001c0074023804e01440114027800e009c004804f006d009e0038017002600240244019800e005c009811e800f001c005c04f008d001e00580090002008c0138019221603b402980170012002c8858733070600f40668017000203b42588383071a0e7c39c871b1c923da45f3806d000e2fa200cc04700a60024000800b060a0064004802316ce1ccc0198b68804f008c0048001001601a4885873300c2014c663804b1999008e6a0804700a60024000800b060a008c00cc3590031008e01180090e662da45118047091e002c00b830516c638f44868b23037a103c075822d094e042471d81a70056052c052806f169a0ec43a440239a820934023400b802e)) (q (ReplayFast.packedGroup 1 0x260018082800b0014004400b8086002a000c00100a100260018008800300040068043001d00361078043001609640088397000200ac00640118086) (ReplayFast.packedGroup 0 0x34003804300060024005800509c60002006c2590015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28546 : (runProg 6 (evenMask 217) (s28546,get4 s28546 0) p28546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [24, 58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h44 h56 h66 h68 h71 h77 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u4 := (R u68 Z141 68)
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s28546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4276 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z5847 u56 56),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u37 Z2278 37),(R Z7267 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z501,(R Z4556 u36 36),Z501,Z501⟩,⟨(R u91 Z1385 91),Z6338,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2446 44),Z7506,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3276⟩,⟨⟨(R u77 Z754 77),(R Z5084 u56 56),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u91 Z1586 91),(R Z6616 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7682,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3568⟩,⟨⟨Z936,Z5482,Z936,Z936⟩,⟨(R u101 Z1940 101),(R Z7000 u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2841,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4340,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1207 8),Z6054,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2353 u38 38),Z7408,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z557 91),Z4624,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),Z6380,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2490 57),Z7537,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3303⟩,⟨⟨(R u8 Z794 8),Z5163,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1649,Z6903,Z1649,Z1649⟩,⟨Z2693,(R (R Z7747 u98 98) u104 104),Z2693,Z2693⟩,Z3639⟩,⟨⟨(R Z1015 u4 4),Z5636,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u57 Z2067 57),Z7025,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2898,Z3854⟩⟩,⟨⟨⟨(R u71 Z346 71),Z4428,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R Z1248 u72 72),Z6090,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2386,(R Z7449 u98 98),Z2386,Z2386⟩,Z3186⟩,⟨⟨(R u77 Z657 77),Z4688,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u30 Z1503 30),Z6472,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2568,Z7562,Z2568,Z2568⟩,Z3372⟩,⟨⟨(R Z827 u72 72),Z5367,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6940,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7788,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3696⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5749 u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2162,(R Z7194 u104 104),Z2162,Z2162⟩,(R u121 Z2937 121),Z4072⟩⟩,⟨⟨⟨(R u77 (R u65 Z443 65) 77),Z4496,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1347,Z6302,Z1347,Z1347⟩,⟨Z2427,Z7474,Z2427,Z2427⟩,Z3234⟩,⟨⟨(R u30 Z691 30),Z4980,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1519 30),(R Z6552 u98 98),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2621,Z7659,Z2621,Z2621⟩,Z3495⟩,⟨⟨Z908,Z5400,Z908,Z908⟩,⟨(R u37 Z1880 37),(R Z6972 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2799,Z7834,Z2799,Z2799⟩,Z3763⟩,⟨⟨Z1108,Z5793,Z1108,Z1108⟩,⟨Z2222,(R Z7228 u98 98),Z2222,Z2222⟩,(R u121 Z2973 121),(R Z4176 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4292,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1173 u7 7),(R Z5857 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z2304 101),(R Z7271 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3052⟩,⟨⟨(R Z509 u66 66),(R Z4572 u36 36),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u91 Z1390 91),Z6345,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2450,Z7510,Z2450,Z2450⟩,(R Z3288 u56 56)⟩,⟨⟨(R u77 (R u71 Z761 71) 77),Z5093,(R u77 (R u71 Z761 71) 77),(R u77 (R u71 Z761 71) 77)⟩,⟨(R u91 Z1596 91),(R Z6626 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2679,Z7686,Z2679,Z2679⟩,Z3577⟩,⟨⟨(R u91 Z967 91),Z5534,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1959 37),Z7006,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2854,Z3821⟩⟩,⟨⟨⟨(R u68 Z187 68),(R Z4356 u56 56),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u8 Z1218 8),(R Z6063 u98 98),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2368,Z7425,Z2368,Z2368⟩,(R u121 Z3138 121)⟩,⟨⟨Z592,Z4644,Z592,Z592⟩,⟨(R u91 Z1424 91),Z6392,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2537,(R Z7543 u104 104),Z2537,Z2537⟩,Z3307⟩,⟨⟨Z804,(R Z5174 u56 56),Z804,Z804⟩,⟨(R Z1653 u94 94),(R Z6909 u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u37 Z2703 37),(R Z7761 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3645⟩,⟨⟨(R u68 Z1025 68),Z5691,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u121 Z2102 121),Z7029,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2908 u104 104),Z3861⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u72 72),Z4444,(R (R u71 (R Z350 u69 69) 71) u72 72),(R (R u71 (R Z350 u69 69) 71) u72 72)⟩,⟨(R Z1252 u72 72),Z6174,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2394,(R Z7453 u104 104),Z2394,Z2394⟩,Z3196⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4708,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u30 Z1507 30),Z6484,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2580,(R (R Z7644 u98 98) u104 104),Z2580,Z2580⟩,Z3378⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5377 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1765,Z6944,Z1765,Z1765⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7804 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3729⟩,⟨⟨(R u21 Z1096 21),(R Z5763 u36 36),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2168 u98 98),Z7199,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2941 121),Z4092⟩⟩,⟨⟨⟨Z480,Z4512,Z480,Z480⟩,⟨(R Z1356 u94 94),Z6314,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2434,Z7479,Z2434,Z2434⟩,Z3258⟩,⟨⟨(R u77 Z702 77),Z5010,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u30 Z1526 30),(R Z6562 u98 98),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2632,(R Z7664 u104 104),Z2632,Z2632⟩,Z3510⟩,⟨⟨Z914,Z5432,Z914,Z914⟩,⟨(R u101 Z1889 101),Z6977,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2803,Z7843,Z2803,Z2803⟩,Z3784⟩,⟨⟨(R u30 Z1112 30),Z5801,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u44 Z2229 44),Z7233,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2977 121),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1184 71),(R Z5871 u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 (R u77 Z2317 77) 101),Z7290,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u27 Z518 27),(R Z4588 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1394,Z6354,Z1394,Z1394⟩,⟨Z2455,(R Z7526 u98 98),Z2455,Z2455⟩,Z3294⟩,⟨⟨(R u71 Z770 71),Z5116,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u30 Z1620 30),Z6668,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2685,(R Z7738 u98 98),Z2685,Z2685⟩,Z3613⟩,⟨⟨(R u91 Z980 91),Z5587,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1970 37),(R Z7011 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2858,Z3825⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4380,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1231,(R Z6070 u104 104),Z1231,Z1231⟩,⟨Z2377,Z7430,Z2377,Z2377⟩,Z3155⟩,⟨⟨Z603,(R Z4659 u56 56),Z603,Z603⟩,⟨(R u91 Z1428 91),(R Z6453 u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2553,Z7553,Z2553,Z2553⟩,Z3311⟩,⟨⟨Z810,(R Z5212 u36 36),Z810,Z810⟩,⟨Z1657,Z6914,Z1657,Z1657⟩,⟨(R u101 Z2729 101),(R Z7766 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3666⟩,⟨⟨(R u68 Z1031 68),Z5723,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z2117,Z7033,Z2117,Z2117⟩,(R u57 Z2929 57),Z3868⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4464,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6202 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2403,Z7459,Z2403,Z2403⟩,(R Z3206 u94 94)⟩,⟨⟨(R u30 Z683 30),Z4724,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 Z1511 30),(R Z6534 u98 98),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2591 u98 98),(R Z7649 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3415⟩,⟨⟨(R Z878 u85 85),Z5384,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1799,Z6950,Z1799,Z1799⟩,⟨Z2790,(R Z7808 u104 104),Z2790,Z2790⟩,Z3745⟩,⟨⟨(R u30 (R u21 Z1100 21) 30),(R (R Z5775 u36 36) u56 56),(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u44 Z2175 44),(R Z7205 u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2945 121),Z4116⟩⟩,⟨⟨⟨Z484,Z4527,Z484,Z484⟩,⟨(R u27 Z1377 27),(R Z6319 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2438,Z7483,Z2438,Z2438⟩,Z3263⟩,⟨⟨Z710,Z5029,Z710,Z710⟩,⟨(R u27 Z1565 27),(R Z6572 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2644,Z7674,Z2644,Z2644⟩,Z3519⟩,⟨⟨Z922,Z5456,Z922,Z922⟩,⟨(R u101 Z1894 101),Z6981,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2817,Z3792⟩,⟨⟨Z1133,Z5820,Z1133,Z1133⟩,⟨(R u44 Z2236 44),Z7237,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2981 121),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4324,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,Z6042,Z1201,Z1201⟩,⟨Z2330,(R Z7403 u104 104),Z2330,Z2330⟩,(R Z3103 u108 108)⟩,⟨⟨(R u91 Z544 91),(R Z4608 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),Z6366,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7531 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3298⟩,⟨⟨(R u8 Z785 8),Z5141,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1631,Z6702,Z1631,Z1631⟩,⟨Z2689,(R (R Z7743 u98 98) u104 104),Z2689,Z2689⟩,Z3632⟩,⟨⟨Z1011,Z5618,Z1011,Z1011⟩,⟨(R u101 Z1998 101),(R Z7015 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2890,Z3837⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z4408 u56 56),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1238,Z6082,Z1238,Z1238⟩,⟨Z2381,(R Z7444 u98 98),Z2381,Z2381⟩,(R u30 Z3173 30)⟩,⟨⟨(R u77 Z645 77),Z4672,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u77 Z1489 77),Z6460,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨Z2560,Z7558,Z2560,Z2560⟩,Z3316⟩,⟨⟨Z819,(R Z5303 u56 56),Z819,Z819⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6934,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),(R Z7773 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3690⟩,⟨⟨(R u68 Z1035 68),Z5736,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u44 Z2132 44),Z7188,(R u44 Z2132 44),(R u44 Z2132 44)⟩,(R u121 Z2933 121),Z3883⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4480,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6224,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2414,(R Z7464 u104 104),Z2414,Z2414⟩,(R Z3210 u94 94)⟩,⟨⟨(R u30 Z687 30),Z4912,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1515 30),(R (R Z6539 u98 98) u104 104),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2600,Z7654,Z2600,Z2600⟩,Z3472⟩,⟨⟨Z898,(R Z5393 u56 56),Z898,Z898⟩,⟨(R u68 Z1854 68),Z6955,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2795,(R Z7812 u104 104),Z2795,Z2795⟩,Z3752⟩,⟨⟨(R u30 (R u21 Z1104 21) 30),(R (R Z5783 u36 36) u56 56),(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R Z2217 u108 108),Z7211,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2950 57),Z4144⟩⟩,⟨⟨⟨Z489,(R Z4540 u56 56),Z489,Z489⟩,⟨(R u91 Z1381 91),Z6328,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2442 44),Z7488,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3268⟩,⟨⟨Z724,Z5039,Z724,Z724⟩,⟨(R u27 Z1572 27),(R Z6608 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2649,Z7678,Z2649,Z2649⟩,Z3525⟩,⟨⟨(R Z932 u66 66),(R (R Z5469 u36 36) u56 56),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1899 101),(R Z6996 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2830 u56 56),Z3810⟩,⟨⟨(R (R Z1142 u85 85) u94 94),(R Z5832 u56 56),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7256 u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 (R u27 Z3003 27) 57),Z4260⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4280,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1147 u94 94),(R Z5848 u56 56),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u37 Z2287 37),(R Z7268 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z504,(R Z4560 u36 36),Z504,Z504⟩,⟨(R u91 Z1387 91),Z6340,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2447 44),Z7507,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3277⟩,⟨⟨(R u71 Z755 71),Z5089,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1590 91),(R Z6618 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2675,Z7683,Z2675,Z2675⟩,Z3572⟩,⟨⟨(R u27 Z941 27),Z5496,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1941 101),(R Z7001 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2845,Z3817⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4344,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1209 8),Z6056,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2354 u38 38),Z7409,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z560 u67 67),Z4632,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u91 Z1421 91),Z6386,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2516 121),(R Z7540 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3304⟩,⟨⟨(R u8 Z795 8),Z5165,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1650,Z6905,Z1650,Z1650⟩,⟨Z2695,(R Z7756 u98 98),Z2695,Z2695⟩,Z3641⟩,⟨⟨(R u68 Z1018 68),(R Z5639 u56 56),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u57 Z2070 57),Z7026,(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2900,Z3858⟩⟩,⟨⟨⟨(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72),(R Z4432 u36 36),(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z347 u67 67) u69 69) 71) u72 72)⟩,⟨Z1249,Z6092,Z1249,Z1249⟩,⟨Z2388,(R Z7450 u98 98),Z2388,Z2388⟩,Z3187⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R Z4696 u56 56),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u30 Z1504 30),Z6474,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2571,Z7563,Z2571,Z2571⟩,Z3373⟩,⟨⟨(R Z828 u72 72),Z5368,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6941,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7789,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3725⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5756 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7196,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2938 121),Z4080⟩⟩,⟨⟨⟨(R u77 (R u65 Z450 65) 77),(R Z4500 u56 56),(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1353,Z6304,Z1353,Z1353⟩,⟨Z2429,Z7476,Z2429,Z2429⟩,Z3239⟩,⟨⟨(R u77 Z698 77),Z4983,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u30 Z1520 30),(R Z6556 u98 98),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2626,(R Z7661 u104 104),Z2626,Z2626⟩,Z3496⟩,⟨⟨Z910,(R Z5404 u56 56),Z910,Z910⟩,⟨(R u37 Z1883 37),Z6973,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2800,Z7836,Z2800,Z2800⟩,Z3775⟩,⟨⟨(R u30 Z1109 30),Z5797,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u44 Z2224 44),Z7229,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2974 121),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4296,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z1180 71),(R Z5865 u56 56),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 Z2307 101),Z7280,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u44 Z3069 44)⟩,⟨⟨(R Z510 u66 66),(R (R Z4576 u36 36) u56 56),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u91 Z1391 91),Z6347,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2451,(R Z7522 u98 98),Z2451,Z2451⟩,Z3291⟩,⟨⟨(R u77 (R u71 Z764 71) 77),Z5094,(R u77 (R u71 Z764 71) 77),(R u77 (R u71 Z764 71) 77)⟩,⟨(R u91 Z1597 91),(R Z6628 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2680,Z7687,Z2680,Z2680⟩,Z3602⟩,⟨⟨(R u91 Z971 91),Z5535,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1960 37),Z7007,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2855,Z3822⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z4360,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨(R Z1223 u56 56),(R Z6064 u98 98),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2371,(R Z7426 u104 104),Z2371,Z2371⟩,(R u121 Z3142 121)⟩,⟨⟨(R u68 Z593 68),Z4648,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1425 91),Z6394,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2541,(R Z7544 u104 104),Z2541,Z2541⟩,Z3308⟩,⟨⟨Z806,(R Z5187 u56 56),Z806,Z806⟩,⟨(R Z1654 u94 94),Z6911,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7762 u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3661⟩,⟨⟨(R u68 Z1027 68),(R Z5704 u56 56),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u121 Z2106 121),Z7030,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2909 u104 104),Z3862⟩⟩,⟨⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),Z4448,(R u71 (R (R Z352 u67 67) u69 69) 71),(R u71 (R (R Z352 u67 67) u69 69) 71)⟩,⟨(R Z1253 u72 72),Z6186,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2395,Z7455,Z2395,Z2395⟩,Z3198⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R Z4712 u56 56),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u30 Z1508 30),Z6488,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2585,(R Z7646 u98 98),Z2585,Z2585⟩,Z3380⟩,⟨⟨(R u65 Z859 65),(R Z5379 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1786 u36 36),Z6945,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2780,(R Z7805 u104 104),Z2780,Z2780⟩,Z3739⟩,⟨⟨(R u30 (R u21 Z1097 21) 30),(R (R Z5764 u36 36) u56 56),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R (R Z2169 u98 98) u108 108),Z7200,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2942 121),Z4096⟩⟩,⟨⟨⟨Z481,(R Z4516 u36 36),Z481,Z481⟩,⟨Z1357,Z6316,Z1357,Z1357⟩,⟨Z2435,Z7480,Z2435,Z2435⟩,Z3259⟩,⟨⟨(R u77 Z704 77),Z5021,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u27 Z1554 27),(R Z6564 u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2639,(R Z7665 u104 104),Z2639,Z2639⟩,Z3512⟩,⟨⟨Z916,(R Z5439 u56 56),Z916,Z916⟩,⟨(R u101 Z1890 101),Z6978,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2804,Z7846,Z2804,Z2804⟩,Z3786⟩,⟨⟨(R u30 Z1113 30),(R Z5812 u56 56),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u44 Z2230 44),Z7234,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2978 121),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4312,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1193 71),(R Z5914 u98 98),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z7399,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,Z3100⟩,⟨⟨(R u27 Z522 27),Z4592,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1396 27),Z6356,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2464,(R Z7527 u98 98),Z2464,Z2464⟩,Z3295⟩,⟨⟨Z777,Z5118,Z777,Z777⟩,⟨(R u30 Z1621 30),Z6688,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2686,(R Z7739 u98 98),Z2686,Z2686⟩,Z3616⟩,⟨⟨(R Z985 u67 67),Z5591,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u37 Z1972 37),(R Z7012 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2886,Z3830⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),(R Z4384 u36 36),(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1232,(R Z6072 u104 104),Z1232,Z1232⟩,⟨Z2378,Z7431,Z2378,Z2378⟩,Z3158⟩,⟨⟨(R u68 Z605 68),(R Z4660 u56 56),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1429 91),(R Z6454 u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2554,Z7554,Z2554,Z2554⟩,Z3312⟩,⟨⟨Z813,Z5215,Z813,Z813⟩,⟨(R Z1658 u94 94),Z6915,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u101 Z2732 101),(R Z7767 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3668⟩,⟨⟨(R u68 Z1032 68),(R Z5728 u56 56),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u44 Z2119 44),Z7034,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 Z2930 121),Z3875⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4468,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6204 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2404,Z7460,Z2404,Z2404⟩,(R Z3207 u94 94)⟩,⟨⟨Z684,Z4728,Z684,Z684⟩,⟨(R u30 Z1512 30),(R Z6536 u98 98),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2592 u98 98),(R Z7650 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3417⟩,⟨⟨Z883,Z5387,Z883,Z883⟩,⟨(R Z1813 u67 67),(R Z6951 u104 104),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2791,(R Z7809 u104 104),Z2791,Z2791⟩,Z3746⟩,⟨⟨(R u21 Z1101 21),(R Z5776 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2181,(R Z7207 u104 104),Z2181,Z2181⟩,(R u57 Z2947 57),Z4120⟩⟩,⟨⟨⟨Z485,Z4528,Z485,Z485⟩,⟨(R u91 Z1378 91),(R Z6320 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2439,Z7484,Z2439,Z2439⟩,Z3264⟩,⟨⟨Z712,(R Z5032 u56 56),Z712,Z712⟩,⟨(R u27 Z1566 27),Z6590,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2645,Z7675,Z2645,Z2645⟩,Z3521⟩,⟨⟨Z924,Z5457,Z924,Z924⟩,⟨(R u101 Z1895 101),(R Z6992 u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2824,Z3793⟩,⟨⟨Z1134,Z5822,Z1134,Z1134⟩,⟨(R u44 Z2239 44),(R (R Z7249 u98 98) u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2982 121),(R Z4240 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1202,Z6044,Z1202,Z1202⟩,⟨Z2335,Z7405,Z2335,Z2335⟩,Z3105⟩,⟨⟨(R u91 Z548 91),Z4612,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),(R Z6370 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2485 u104 104),Z7533,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3299⟩,⟨⟨(R u8 Z786 8),(R Z5144 u56 56),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1640,Z6704,Z1640,Z1640⟩,⟨Z2690,(R (R Z7744 u98 98) u104 104),Z2690,Z2690⟩,Z3633⟩,⟨⟨(R Z1012 u4 4),Z5619,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z7022,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2892,Z3839⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4412,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z1240,Z6084,Z1240,Z1240⟩,⟨Z2382,(R (R Z7445 u98 98) u104 104),Z2382,Z2382⟩,(R u30 Z3174 30)⟩,⟨⟨(R u77 Z647 77),Z4676,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6462 u104 104),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2561,Z7559,Z2561,Z2561⟩,Z3326⟩,⟨⟨Z822,Z5332,Z822,Z822⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6936 u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2753,(R Z7774 u104 104),Z2753,Z2753⟩,Z3691⟩,⟨⟨Z1037,(R Z5739 u56 56),Z1037,Z1037⟩,⟨(R u44 Z2133 44),Z7190,(R u44 Z2133 44),(R u44 Z2133 44)⟩,(R u121 Z2934 121),Z3888⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4484,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z6232,Z1307,Z1307⟩,⟨Z2415,(R Z7465 u104 104),Z2415,Z2415⟩,Z3211⟩,⟨⟨(R u30 Z688 30),(R Z4917 u56 56),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1516 30),(R (R Z6540 u98 98) u104 104),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2606,Z7655,Z2606,Z2606⟩,Z3488⟩,⟨⟨Z901,Z5394,Z901,Z901⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6956,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2796,(R Z7814 u104 104),Z2796,Z2796⟩,Z3754⟩,⟨⟨(R u21 Z1105 21),(R (R Z5785 u36 36) u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2219 u108 108),Z7212,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2951 57),Z4148⟩⟩,⟨⟨⟨Z491,Z4544,Z491,Z491⟩,⟨(R u91 Z1382 91),Z6329,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2443,(R Z7502 u98 98),Z2443,Z2443⟩,Z3270⟩,⟨⟨(R u77 Z751 77),(R Z5047 u56 56),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u91 Z1580 91),(R Z6610 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2651,Z7679,Z2651,Z2651⟩,Z3539⟩,⟨⟨(R Z933 u66 66),Z5474,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1901 101),(R Z6997 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2836,Z3811⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R Z5834 u56 56),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z7257 u104 104),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 (R u27 Z3012 27) 57),Z4264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4284,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1148,(R Z5849 u56 56),Z1148,Z1148⟩,⟨(R u37 Z2290 37),(R Z7269 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z506 u66 66),(R Z4564 u36 36),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u91 Z1388 91),Z6342,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2448 44),Z7508,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3280⟩,⟨⟨(R u71 Z758 71),Z5090,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1591 91),(R Z6620 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2677,Z7684,Z2677,Z2677⟩,Z3574⟩,⟨⟨(R u27 Z945 27),(R Z5505 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1957 u98 98) u104 104),Z7003,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,Z2850,Z3818⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4348,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1213 8),(R Z6061 u98 98),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2355 u38 38),Z7410,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨Z565,(R Z4636 u56 56),Z565,Z565⟩,⟨(R u91 Z1422 91),Z6388,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2523 121),(R Z7541 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3305⟩,⟨⟨(R u8 Z797 8),(R Z5168 u56 56),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1651,(R Z6907 u98 98),Z1651,Z1651⟩,⟨Z2699,(R Z7757 u98 98),Z2699,Z2699⟩,Z3642⟩,⟨⟨Z1019,(R Z5649 u56 56),Z1019,Z1019⟩,⟨(R u121 Z2093 121),Z7027,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2903,Z3859⟩⟩,⟨⟨⟨(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72),Z4436,(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1250 u72 72),Z6094,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2389,(R Z7451 u98 98),Z2389,Z2389⟩,Z3192⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4700,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u30 Z1505 30),Z6476,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2574,Z7564,Z2574,Z2574⟩,Z3375⟩,⟨⟨(R Z829 u72 72),Z5370,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6942,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7794,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3726⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z5757 u36 36) u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2165 u98 98) u108 108),Z7197,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2939 121),(R Z4084 u36 36)⟩⟩,⟨⟨⟨Z459,Z4504,Z459,Z459⟩,⟨(R Z1354 u94 94),(R Z6310 u98 98),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2430,Z7477,Z2430,Z2430⟩,Z3245⟩,⟨⟨(R u77 Z699 77),Z4991,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u30 Z1521 30),(R Z6558 u98 98),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2627,(R Z7662 u104 104),Z2627,Z2627⟩,Z3508⟩,⟨⟨Z911,(R Z5412 u56 56),Z911,Z911⟩,⟨(R u37 Z1885 37),(R Z6974 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2801,Z7837,Z2801,Z2801⟩,Z3776⟩,⟨⟨(R u30 Z1110 30),Z5799,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u44 Z2226 44),(R Z7230 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2975 121),Z4184⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4300 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1181,(R Z5869 u56 56),Z1181,Z1181⟩,⟨(R u101 Z2310 101),Z7284,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3074⟩,⟨⟨(R Z511 u66 66),(R Z4580 u36 36),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u91 Z1392 91),Z6348,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2452 44),(R (R Z7523 u98 98) u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3292⟩,⟨⟨(R u77 (R u71 Z765 71) 77),Z5095,(R u77 (R u71 Z765 71) 77),(R u77 (R u71 Z765 71) 77)⟩,⟨(R u91 Z1598 91),Z6664,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2681,(R (R Z7733 u98 98) u104 104),Z2681,Z2681⟩,Z3603⟩,⟨⟨(R u91 Z973 91),(R Z5538 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1961 37),Z7008,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2856,Z3823⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z4364,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨Z1228,Z6066,Z1228,Z1228⟩,⟨Z2374,Z7428,Z2374,Z2374⟩,(R u121 Z3144 121)⟩,⟨⟨(R u68 Z596 68),Z4652,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1426 91),Z6396,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2547,(R Z7545 u104 104),Z2547,Z2547⟩,Z3309⟩,⟨⟨Z807,(R Z5188 u56 56),Z807,Z807⟩,⟨(R Z1655 u94 94),Z6912,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u37 Z2714 37),(R Z7763 u98 98),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3663⟩,⟨⟨Z1028,Z5718,Z1028,Z1028⟩,⟨(R u121 Z2109 121),Z7031,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2910 u104 104),Z3864⟩⟩,⟨⟨⟨(R u8 Z367 8),(R Z4456 u56 56),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6194 u98 98),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2398,Z7456,Z2398,Z2398⟩,Z3201⟩,⟨⟨Z671,(R Z4716 u56 56),Z671,Z671⟩,⟨(R u30 Z1509 30),Z6490,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2588 u98 98),(R Z7647 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3394⟩,⟨⟨(R u65 Z866 65),Z5382,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1787 u36 36),Z6947,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2781,(R Z7806 u104 104),Z2781,Z2781⟩,Z3742⟩,⟨⟨(R u21 Z1098 21),(R (R Z5770 u36 36) u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2170,Z7201,Z2170,Z2170⟩,(R u121 Z2943 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨Z482,Z4520,Z482,Z482⟩,⟨(R Z1358 u94 94),(R Z6317 u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u44 Z2436 44),Z7481,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3260⟩,⟨⟨(R u77 Z706 77),Z5022,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u27 Z1560 27),(R Z6568 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2641,(R Z7666 u104 104),Z2641,Z2641⟩,Z3515⟩,⟨⟨Z918,Z5443,Z918,Z918⟩,⟨(R u101 Z1891 101),Z6979,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2805,Z7849,Z2805,Z2805⟩,Z3787⟩,⟨⟨Z1114,Z5817,Z1114,Z1114⟩,⟨(R u44 Z2233 44),Z7235,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2979 121),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4316,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1194 71),Z6034,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R Z7401 u98 98),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u27 Z531 27),Z4596,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),(R Z6362 u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2477,(R Z7528 u98 98),Z2477,Z2477⟩,Z3296⟩,⟨⟨Z778,Z5127,Z778,Z778⟩,⟨(R u30 Z1622 30),Z6690,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2687,(R Z7740 u98 98),Z2687,Z2687⟩,Z3619⟩,⟨⟨Z989,Z5601,Z989,Z989⟩,⟨(R u101 Z1996 101),(R Z7013 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2887,Z3833⟩⟩,⟨⟨⟨Z247,Z4396,Z247,Z247⟩,⟨Z1234,Z6078,Z1234,Z1234⟩,⟨Z2379,Z7432,Z2379,Z2379⟩,(R u30 Z3167 30)⟩,⟨⟨(R u68 Z608 68),Z4664,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1430 91),(R Z6455 u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2557,Z7555,Z2557,Z2557⟩,Z3314⟩,⟨⟨Z815,(R Z5264 u56 56),Z815,Z815⟩,⟨Z1659,Z6916,Z1659,Z1659⟩,⟨(R u101 Z2734 101),(R Z7770 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3670⟩,⟨⟨Z1033,Z5731,Z1033,Z1033⟩,⟨(R u44 Z2128 44),Z7035,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2931 121),Z3880⟩⟩,⟨⟨⟨(R u8 (R (R Z378 u4 4) u7 7) 8),Z4472,(R u8 (R (R Z378 u4 4) u7 7) 8),(R u8 (R (R Z378 u4 4) u7 7) 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6210,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2406,(R Z7462 u104 104),Z2406,Z2406⟩,(R Z3208 u94 94)⟩,⟨⟨(R u30 Z685 30),Z4732,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1513 30),(R (R Z6537 u98 98) u104 104),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2593 u98 98),(R Z7651 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3418⟩,⟨⟨Z894,Z5390,Z894,Z894⟩,⟨(R Z1814 u67 67),Z6953,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2792,(R Z7810 u104 104),Z2792,Z2792⟩,Z3747⟩,⟨⟨(R u21 Z1102 21),(R (R Z5779 u36 36) u56 56),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2207,Z7209,Z2207,Z2207⟩,(R u57 Z2948 57),Z4128⟩⟩,⟨⟨⟨Z486,Z4532,Z486,Z486⟩,⟨(R u91 Z1379 91),Z6325,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2440 44),Z7485,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3265⟩,⟨⟨Z715,Z5033,Z715,Z715⟩,⟨(R u27 Z1570 27),Z6600,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2646,Z7676,Z2646,Z2646⟩,Z3522⟩,⟨⟨Z927,(R Z5460 u56 56),Z927,Z927⟩,⟨(R u101 Z1896 101),(R (R Z6993 u98 98) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R Z2827 u56 56),Z3795⟩,⟨⟨Z1137,(R Z5824 u56 56),Z1137,Z1137⟩,⟨(R u44 Z2242 44),(R Z7254 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z2998,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4332 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1204 8),Z6046,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2350 u38 38),Z7406,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),Z4616,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),(R Z6372 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7535,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3301⟩,⟨⟨(R u8 Z788 8),Z5146,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1641,Z6712,Z1641,Z1641⟩,⟨Z2691,(R (R Z7745 u98 98) u104 104),Z2691,Z2691⟩,Z3635⟩,⟨⟨(R Z1013 u4 4),Z5625,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z7023,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,Z2894,Z3840⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4416,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z1242,Z6086,Z1242,Z1242⟩,⟨Z2383,(R Z7447 u98 98),Z2383,Z2383⟩,(R u30 Z3176 30)⟩,⟨⟨(R u77 Z648 77),(R Z4680 u56 56),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u30 Z1501 30),(R Z6464 u104 104),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2563,Z7560,Z2563,Z2563⟩,Z3339⟩,⟨⟨(R Z824 u72 72),Z5364,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6937,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2758,(R Z7775 u104 104),Z2758,Z2758⟩,Z3692⟩,⟨⟨(R u21 Z1044 21),(R Z5747 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2135,(R Z7192 u98 98),Z2135,Z2135⟩,(R u121 Z2935 121),Z4060⟩⟩,⟨⟨⟨(R u77 (R u65 Z437 65) 77),Z4488,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u30 Z1324 30),Z6294,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2418,(R Z7466 u104 104),Z2418,Z2418⟩,Z3219⟩,⟨⟨Z689,Z4953,Z689,Z689⟩,⟨(R u30 Z1517 30),(R Z6548 u98 98),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2616,Z7657,Z2616,Z2616⟩,Z3489⟩,⟨⟨Z904,Z5397,Z904,Z904⟩,⟨(R u37 Z1878 37),Z6957,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2797,(R Z7815 u104 104),Z2797,Z2797⟩,Z3755⟩,⟨⟨(R u30 Z1106 30),Z5789,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z2220 u108 108),Z7213,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2952 57),Z4160⟩⟩,⟨⟨⟨Z497,Z4548,Z497,Z497⟩,⟨(R u91 Z1383 91),Z6334,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2444,Z7503,Z2444,Z2444⟩,Z3271⟩,⟨⟨(R u77 (R u71 Z752 71) 77),Z5058,(R u77 (R u71 Z752 71) 77),(R u77 (R u71 Z752 71) 77)⟩,⟨(R u91 Z1584 91),(R Z6612 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2656,Z7680,Z2656,Z2656⟩,Z3546⟩,⟨⟨(R Z934 u66 66),Z5479,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6998 u98 98),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2837,Z3813⟩,⟨⟨(R Z1144 u85 85),(R Z5839 u56 56),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7262,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 (R u27 Z3014 27) 57),Z4268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4288,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1152 21),(R Z5853 u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2299 u13 13),(R Z7270 u104 104),(R Z2299 u13 13),(R Z2299 u13 13)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z507 u66 66),(R Z4568 u36 36),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u91 Z1389 91),Z6344,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2449,Z7509,Z2449,Z2449⟩,Z3283⟩,⟨⟨(R u71 Z759 71),Z5091,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u91 Z1592 91),(R Z6624 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2678,Z7685,Z2678,Z2678⟩,Z3575⟩,⟨⟨(R u27 Z954 27),Z5533,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1958,Z7004,Z1958,Z1958⟩,Z2853,Z3820⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4352,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1215 8),(R Z6062 u98 98),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2367,(R Z7424 u98 98),Z2367,Z2367⟩,(R u121 Z3137 121)⟩,⟨⟨(R u44 Z578 44),Z4640,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1423 91),Z6390,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2529 121),(R Z7542 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3306⟩,⟨⟨Z800,Z5171,Z800,Z800⟩,⟨Z1652,Z6908,Z1652,Z1652⟩,⟨Z2700,(R Z7760 u98 98),Z2700,Z2700⟩,Z3644⟩,⟨⟨(R u68 Z1021 68),Z5656,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u121 Z2096 121),Z7028,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2906 u104 104),Z3860⟩⟩,⟨⟨⟨(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72),Z4440,(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z349 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1251 u72 72),Z6096,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2392,(R Z7452 u98 98),Z2392,Z2392⟩,Z3195⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4704,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u30 Z1506 30),Z6482,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2578,(R Z7643 u98 98),Z2578,Z2578⟩,Z3376⟩,⟨⟨Z830,(R Z5376 u36 36),Z830,Z830⟩,⟨(R Z1737 u38 38),Z6943,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2778 u38 38),(R Z7803 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3727⟩,⟨⟨Z1095,(R Z5761 u36 36),Z1095,Z1095⟩,⟨(R (R Z2167 u98 98) u108 108),Z7198,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2940 121),Z4088⟩⟩,⟨⟨⟨Z475,Z4508,Z475,Z475⟩,⟨(R Z1355 u94 94),(R Z6312 u98 98),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2432,Z7478,Z2432,Z2432⟩,Z3246⟩,⟨⟨(R u77 Z701 77),Z5003,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u30 Z1524 30),(R Z6560 u98 98),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2630,(R Z7663 u104 104),Z2630,Z2630⟩,Z3509⟩,⟨⟨Z913,Z5431,Z913,Z913⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6976,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2802,Z7840,Z2802,Z2802⟩,Z3780⟩,⟨⟨Z1111,Z5800,Z1111,Z1111⟩,⟨(R u44 Z2227 44),Z7232,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2976 121),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4304,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1182 71),(R Z5870 u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u101 (R u77 Z2311 77) 101),Z7287,(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,Z3096⟩,⟨⟨Z512,(R Z4584 u36 36),Z512,Z512⟩,⟨(R u91 Z1393 91),Z6353,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2453 44),(R Z7525 u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3293⟩,⟨⟨(R u71 Z768 71),Z5115,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1606,Z6666,Z1606,Z1606⟩,⟨Z2684,(R Z7735 u98 98),Z2684,Z2684⟩,Z3604⟩,⟨⟨(R u91 Z977 91),(R Z5583 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1969 37),(R Z7010 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2857,Z3824⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z4368,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨Z1229,Z6068,Z1229,Z1229⟩,⟨Z2376,Z7429,Z2376,Z2376⟩,(R u121 Z3149 121)⟩,⟨⟨(R u68 Z602 68),Z4656,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1427 91),Z6400,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2548,Z7552,Z2548,Z2548⟩,Z3310⟩,⟨⟨Z809,(R Z5189 u56 56),Z809,Z809⟩,⟨(R Z1656 u94 94),Z6913,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7764 u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3665⟩,⟨⟨(R u68 Z1029 68),(R Z5721 u56 56),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z2112,Z7032,Z2112,Z2112⟩,(R Z2911 u104 104),Z3866⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4460,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6196 u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2401,Z7458,Z2401,Z2401⟩,Z3205⟩,⟨⟨Z682,(R Z4720 u56 56),Z682,Z682⟩,⟨(R u30 Z1510 30),Z6492,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2590 u98 98),(R Z7648 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3413⟩,⟨⟨(R u65 Z872 65),Z5383,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1788 u36 36),(R Z6949 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2788,(R Z7807 u104 104),Z2788,Z2788⟩,Z3743⟩,⟨⟨(R u21 Z1099 21),(R Z5774 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z2172 44),Z7203,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2944 121),Z4112⟩⟩,⟨⟨⟨Z483,Z4524,Z483,Z483⟩,⟨(R u27 Z1364 27),(R Z6318 u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2437,Z7482,Z2437,Z2437⟩,Z3262⟩,⟨⟨Z708,Z5026,Z708,Z708⟩,⟨(R u27 Z1564 27),(R Z6570 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2642,Z7673,Z2642,Z2642⟩,Z3517⟩,⟨⟨Z920,(R Z5454 u36 36),Z920,Z920⟩,⟨(R u101 Z1892 101),Z6980,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2806,Z3789⟩,⟨⟨(R u30 Z1115 30),(R Z5819 u56 56),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u44 Z2235 44),Z7236,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2980 121),(R Z4216 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4320,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1196 u85 85),Z6036,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2329,Z7402,Z2329,Z2329⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z541 91),Z4600,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),(R Z6364 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7529 u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3297⟩,⟨⟨(R u8 Z782 8),Z5139,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1626,Z6692,Z1626,Z1626⟩,⟨Z2688,(R (R Z7742 u98 98) u104 104),Z2688,Z2688⟩,Z3620⟩,⟨⟨Z1002,(R (R Z5613 u36 36) u56 56),Z1002,Z1002⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z7014 u104 104),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2889,Z3835⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4404,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1236,Z6080,Z1236,Z1236⟩,⟨Z2380,Z7433,Z2380,Z2380⟩,Z3172⟩,⟨⟨(R Z614 u108 108),Z4668,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1447,(R Z6456 u98 98),Z1447,Z1447⟩,⟨Z2558,Z7557,Z2558,Z2558⟩,Z3315⟩,⟨⟨Z816,(R (R Z5273 u36 36) u56 56),Z816,Z816⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6932,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),(R Z7771 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3689⟩,⟨⟨(R u68 Z1034 68),(R Z5734 u56 56),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u44 Z2130 44),Z7036,(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2932 121),Z3881⟩⟩,⟨⟨⟨Z406,(R Z4476 u36 36),Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6222,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2407,(R Z7463 u104 104),Z2407,Z2407⟩,(R Z3209 u94 94)⟩,⟨⟨Z686,Z4910,Z686,Z686⟩,⟨(R u30 Z1514 30),(R (R Z6538 u98 98) u104 104),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2594,(R Z7652 u104 104),Z2594,Z2594⟩,Z3470⟩,⟨⟨Z896,Z5391,Z896,Z896⟩,⟨(R Z1817 u67 67),Z6954,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2794,(R Z7811 u104 104),Z2794,Z2794⟩,Z3750⟩,⟨⟨(R u30 (R u21 Z1103 21) 30),(R Z5780 u36 36),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨Z2211,Z7210,Z2211,Z2211⟩,(R u57 Z2949 57),Z4132⟩⟩,⟨⟨⟨Z488,Z4536,Z488,Z488⟩,⟨(R u91 Z1380 91),Z6326,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2441 44),Z7486,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3267⟩,⟨⟨(R Z723 u94 94),Z5036,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u27 Z1571 27),(R Z6606 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2647,Z7677,Z2647,Z2647⟩,Z3524⟩,⟨⟨(R Z930 u66 66),(R Z5467 u36 36),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1898 101),(R Z6995 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2829 u56 56),Z3799⟩,⟨⟨Z1140,(R Z5828 u56 56),Z1140,Z1140⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z7255 u98 98),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z2999,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4336,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1206,Z6048,Z1206,Z1206⟩,⟨(R Z2351 u38 38),Z7407,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z554 91),Z4620,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),Z6378,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7536,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3302⟩,⟨⟨(R u8 Z791 8),(R Z5161 u56 56),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1642,Z6902,Z1642,Z1642⟩,⟨Z2692,(R (R Z7746 u98 98) u104 104),Z2692,Z2692⟩,Z3637⟩,⟨⟨(R Z1014 u4 4),(R Z5628 u56 56),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7024,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2896,Z3841⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4424,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1245,Z6088,Z1245,Z1245⟩,⟨Z2385,(R Z7448 u98 98),Z2385,Z2385⟩,(R u30 Z3178 30)⟩,⟨⟨(R u77 Z651 77),Z4684,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u30 Z1502 30),Z6470,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2565,Z7561,Z2565,Z2565⟩,Z3341⟩,⟨⟨(R Z825 u72 72),Z5365,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6938 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2771,Z7782,Z2771,Z2771⟩,Z3694⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z5748 u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2150,Z7193,Z2150,Z2150⟩,(R u121 Z2936 121),Z4064⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4492,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1331,Z6296,Z1331,Z1331⟩,⟨Z2421,(R Z7467 u104 104),Z2421,Z2421⟩,Z3233⟩,⟨⟨(R u30 Z690 30),Z4960,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1518 30),(R Z6550 u98 98),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2618,Z7658,Z2618,Z2618⟩,Z3491⟩,⟨⟨Z906,(R Z5399 u56 56),Z906,Z906⟩,⟨(R u37 Z1879 37),Z6958,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2798,(R Z7817 u104 104),Z2798,Z2798⟩,Z3756⟩,⟨⟨Z1107,(R Z5792 u56 56),Z1107,Z1107⟩,⟨(R Z2221 u108 108),Z7214,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2956 57),Z4164⟩⟩,⟨⟨⟨Z498,Z4552,Z498,Z498⟩,⟨(R u91 Z1384 91),Z6336,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2445,(R Z7504 u104 104),Z2445,Z2445⟩,Z3274⟩,⟨⟨(R u77 Z753 77),Z5072,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u91 Z1585 91),(R Z6614 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2662,Z7681,Z2662,Z2662⟩,Z3563⟩,⟨⟨(R Z935 u66 66),Z5481,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z1939 101),(R Z6999 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2839,Z3814⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R Z5843 u56 56),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2276,(R Z7266 u104 104),Z2276,Z2276⟩,(R u57 (R u27 Z3015 27) 57),Z4272⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28546 ok28546)
